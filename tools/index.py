"""Build the two public indexes from per-problem data. No third-party imports."""
import argparse
import json
import os
from pathlib import Path
import re
from urllib.parse import unquote, urlparse

ROOT = Path(__file__).resolve().parents[1]
PROBLEMS = ROOT / "problems"
STATUS = {
    "open": "Open",
    "partial": "Partial result",
    "candidate": "Candidate proof",
    "confirmed": "Confirmed result",
}
KEYS = ("title", "status", "source", "question", "progress", "next")
SLUG = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def label(text):
    return text.replace("[", r"\[").replace("]", r"\]").replace("|", r"\|")


def read_problems():
    items = {}
    for folder in sorted(PROBLEMS.iterdir()):
        if not folder.is_dir() or folder.name.startswith((".", "_")):
            continue
        slug = folder.name
        require(SLUG.fullmatch(slug), f"Use a lowercase slug for {slug}")
        require((folder / "README.md").is_file(), f"Missing README in {slug}")
        meta = json.loads((folder / "problem.json").read_text(encoding="utf-8"))
        for key in KEYS:
            value = meta.get(key)
            require(isinstance(value, str) and value.strip() and "\n" not in value,
                    f"{slug}: supply one line for {key}")
        url = urlparse(meta["source"])
        require(url.scheme in ("http", "https") and url.netloc, f"{slug}: source URL")
        require(meta["status"] in STATUS, f"{slug}: invalid status")
        if meta["status"] == "confirmed":
            require(str(meta.get("confirmation", "")).startswith("https://"),
                    f"{slug}: cite the public confirmation")
        require(isinstance(meta.get("related"), dict), f"{slug}: related must be an object")
        items[slug] = meta
    require(items, "No problems found")
    return items


def build():
    items = read_problems()
    pairs = {}
    index = ["# Problem index", "", "[Lab home](README.md) · [Failed approaches](ATTEMPTS.md) · [How to contribute](CONTRIBUTING.md)", "",
             "Each status describes this repository's progress. A candidate still needs external review. The source link gives the original question or list.", "",
             "| Problem | Status | Next investigation |", "| --- | --- | --- |"]
    attempts = ["# Failed approaches and limits", "",
                "[Problem index](INDEX.md) · [How to contribute](CONTRIBUTING.md)", "",
                "A failed approach can disprove a proposed lemma or rule out a search space. It rarely settles the original question. Each note records the scope of its evidence."]
    descriptions = []
    for slug, info in items.items():
        title = label(info["title"])
        ref = f"[{title}](problems/{slug}/README.md)"
        status = STATUS[info["status"]]
        if info["status"] == "confirmed":
            status = f"[{status}]({info['confirmation']})"
        index.append(f"| {ref} | {status} | {label(info['next'])} |")
        descriptions.extend(["", f"### {ref}", "", info["question"], "",
                             info["progress"], "", f"[Source]({info['source']})"])
        notes = sorted((PROBLEMS / slug / "attempts").glob("*.md"))
        if notes:
            attempts.extend(["", f"## {ref}", ""])
        for path in notes:
            text = path.read_text(encoding="utf-8")
            heading = text.split("\n", 1)[0]
            require(SLUG.fullmatch(path.stem) and heading.startswith("# ") and heading[2:].strip(),
                    f"Use a slug and a first-line title for {path.name}")
            attempts.append(f"- [{label(heading[2:])}]({path.relative_to(ROOT).as_posix()})")
        for other, why in info["related"].items():
            require(other in items and other != slug, f"{slug}: invalid connection to {other}")
            require(isinstance(why, str) and why.strip() and "\n" not in why, f"{slug}: explain {other}")
            pair = tuple(sorted((slug, other)))
            require(pair not in pairs, f"Record {pair} only once")
            pairs[pair] = why
    index.extend(["", "## Connections", "",
                  "These are links between ideas or methods. None by itself implies a reduction or a proof.", ""])
    for (a, b), why in sorted(pairs.items()):
        index.append(f"- [{a}](problems/{a}/README.md) ↔ [{b}](problems/{b}/README.md) — {why}")
    index.extend(["", "## Questions and progress", *descriptions])
    for name, lines in [("INDEX.md", index), ("ATTEMPTS.md", attempts)]:
        yield ROOT / name, "\n".join(lines) + "\n"


def markdown_files():
    for parent, dirs, files in os.walk(ROOT):
        dirs[:] = [d for d in dirs if (not d.startswith(".") or d == ".github")
                   and d not in {"build", "tmp", "node_modules", "__pycache__"}]
        for f in files:
            if f.endswith(".md"):
                yield Path(parent) / f


def check_links():
    # Only local inline links. Remote pages and section anchors need human review.
    for md in markdown_files():
        for dest in re.findall(r"\]\(([^()\s]+)\)", md.read_text(encoding="utf-8")):
            parsed = urlparse(dest)
            if parsed.scheme or not parsed.path:
                continue
            p = (md.parent / unquote(parsed.path)).resolve()
            require(p.is_relative_to(ROOT) and p.exists(), f"{md.relative_to(ROOT)}: broken link to {dest}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true", help="fail if generated indexes are stale")
    args = cli.parse_args()
    for path, content in build():
        if args.check:
            require(path.is_file() and path.read_text(encoding="utf-8") == content,
                    f"{path.name} is stale. Run python3 tools/index.py")
        else:
            path.write_text(content, encoding="utf-8")
    check_links()
    print("Problem metadata, indexes and local file links passed.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        raise SystemExit(str(error))
