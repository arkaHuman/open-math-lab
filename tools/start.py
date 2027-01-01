"""Scaffold one new problem or a failure note without overwriting anyone's work."""
import argparse
import json
from urllib.parse import urlparse
from index import ROOT, PROBLEMS, SLUG


def slug(value):
    if not SLUG.fullmatch(value):
        raise argparse.ArgumentTypeError("use lowercase letters, digits and single hyphens")
    return value


def single_line(value):
    if not value.strip() or len(value.splitlines()) != 1:
        raise argparse.ArgumentTypeError("expected one nonempty line")
    return value.strip()


def source(value):
    parsed = urlparse(single_line(value))
    if parsed.scheme not in ("http", "https") or not parsed.netloc:
        raise argparse.ArgumentTypeError("use a public source URL")
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    kinds = parser.add_subparsers(dest="kind", required=True)
    problem = kinds.add_parser("problem", help="create a problem folder")
    attempt = kinds.add_parser("attempt", help="add a note to an existing problem")
    for kind in (problem, attempt):
        kind.add_argument("problem", type=slug)
        kind.add_argument("--title", required=True, type=single_line)
    problem.add_argument("--source", required=True, type=source)
    problem.add_argument("--question", required=True, type=single_line)
    attempt.add_argument("name", type=slug)
    args = parser.parse_args()
    folder = PROBLEMS / args.problem
    if folder.is_symlink() or (folder / "attempts").is_symlink():
        parser.error("choose a regular problem directory")
    if args.kind == "problem":
        folder.mkdir(exist_ok=False)
        meta = dict(title=args.title, status="open", source=args.source, question=args.question,
                    progress="No result recorded yet.", next="Check the source and reproduce a baseline.",
                    related={})
        (folder / "problem.json").write_text(json.dumps(meta, ensure_ascii=False, indent=2) + "\n",
                                             encoding="utf-8")
        new = folder / "README.md"
        body = f"# {args.title}\n\n{args.question}\n\n[Original source]({args.source})\n\n"
        body += "## Status\n\nOpen. No result recorded here yet.\n"
    else:
        if not (folder / "problem.json").is_file():
            parser.error("unknown problem slug")
        new = folder / "attempts" / (args.name + ".md")
        new.parent.mkdir(exist_ok=True)
        template = (ROOT / "templates/attempt.md").read_text(encoding="utf-8")
        body = "# " + args.title + "\n" + template.split("\n", 1)[1]
    with new.open("x", encoding="utf-8") as f:
        f.write(body)
    print(f"Edit {new.relative_to(ROOT)} and the metadata, then run python3 tools/index.py")


if __name__ == "__main__":
    try:
        main()
    except FileExistsError as error:
        raise SystemExit("Already exists, leaving it untouched: " + str(error.filename))
