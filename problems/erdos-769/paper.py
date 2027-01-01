"""Build the review PDF from counts.tex with Tectonic, pypdf and ReportLab."""

from io import BytesIO
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas

ROOT = Path(__file__).resolve().parent
TITLE = "The first attainable counts in high-dimensional cube dissections"
INK, TEAL, RULE, TINT = map(HexColor, ("#122C40", "#006F70", "#BCD3D3", "#C9E9E4"))


def corner_example(c):
    """Show a two-dimensional example in the first page's reserved space."""
    c.setFillColor(TEAL)
    c.setFont("Helvetica-Bold", 9)
    c.drawString(66, 175, "THE CORNER CONSTRUCTION")
    c.setFillColor(INK)
    c.setFont("Helvetica", 10)
    c.drawString(66, 155, "In two dimensions a grid of nine squares")
    c.drawString(66, 141, "becomes six after a single corner merge.")
    c.drawString(66, 121, "The highlighted region keeps its area.")
    c.setLineWidth(0.8)
    c.setStrokeColor(TEAL)
    for x, merged in [(340, False), (456, True)]:
        c.setFillColor(TINT)
        c.rect(x, 101, 60, 60, fill=1, stroke=0)
        c.rect(x, 101, 90, 90)
        for i in (1, 2):
            start = 60 if merged and i == 1 else 0
            c.line(x + start, 101 + 30 * i, x + 90, 101 + 30 * i)
            c.line(x + 30 * i, 101 + start, x + 30 * i, 191)
    c.line(436, 146, 450, 146)
    c.line(446, 150, 450, 146)
    c.line(446, 142, 450, 146)


def obstruction(c):
    """Use the checked quarter-unit certificate in the argument on page 19."""
    from check_nine import EIGHT

    colors = {4: HexColor("#FFFFFF"), 5: TINT, 6: HexColor("#E2E8EE")}
    c.setLineWidth(0.7)
    c.setStrokeColor(INK)
    for line in EIGHT.splitlines()[1:]:
        x, y, side = map(int, line.split())
        c.setFillColor(colors[side])
        c.rect(88+7*x, 82+7*y, 7*side, 7*side, fill=1, stroke=1)
        c.setFillColor(INK)
        c.setFont("Helvetica", 9)
        c.drawCentredString(88+7*(x+side/2), 79+7*(y+side/2), str(side))
    c.setFillColor(TEAL)
    c.setFont("Helvetica-Bold", 9)
    c.drawString(237, 246, "A PLANE WITH EIGHT BAD SQUARES")
    c.setFont("Helvetica", 10)
    c.setFillColor(INK)
    c.drawString(237, 222, "All labels give side lengths in quarter units.")
    for k, (side, description) in enumerate([
        (5, "Eight bad squares of side 5/4"),
        (6, "Six permitted squares of side 3/2"),
        (4, "Two unit squares"),
    ]):
        y = 190 - 23*k
        c.setFillColor(colors[side])
        c.rect(237, y-1, 10, 10, fill=1, stroke=1)
        c.setFillColor(INK)
        c.drawString(256, y, description)
    c.drawString(237, 109, "The two blocks span a total vertical length of 5,")
    c.drawString(237, 95, "four times the shortest active side.")


def furniture(number, total):
    result = BytesIO()
    c = canvas.Canvas(result, pagesize=(612, 792), invariant=1)
    c.setStrokeColor(RULE)
    c.setLineWidth(0.6)
    c.line(66, 740, 546, 740)
    c.line(66, 52, 546, 52)
    c.setFont("Helvetica-Bold", 8.5)
    c.setFillColor(TEAL)
    c.drawString(66, 752, "OPEN MATH LAB     /     GEOMETRY")
    c.drawRightString(546, 32, f"{number:02d}    /    {total:02d}")
    c.setFillColor(INK)
    c.setFont("Helvetica", 8.5)
    c.drawRightString(546, 752, "Cube dissections     /     Problem 769")
    c.drawString(66, 32, "Research draft for review     /     1 January 2027")
    if number == 1:
        corner_example(c)
    elif number == 19 and total == 22:
        obstruction(c)
    c.save()
    result.seek(0)
    return PdfReader(result).pages[0]


def build():
    with TemporaryDirectory() as work:
        subprocess.run(["tectonic", "-X", "compile", "-o", work, "counts.tex"],
                       cwd=ROOT, check=True)
        reader = PdfReader(Path(work) / "counts.pdf")
        writer = PdfWriter()
        writer.add_metadata({"/Title": TITLE, "/Author": "Open Math Lab",
                             "/Subject": "AI-assisted candidate proof for review"})
        for i, page in enumerate(reader.pages, 1):
            page.merge_page(furniture(i, len(reader.pages)))
            writer.add_page(page)
        target = ROOT / "output" / "pdf" / "counts.pdf"
        target.parent.mkdir(exist_ok=True, parents=True)
        with target.open("wb") as stream:
            writer.write(stream)


if __name__ == "__main__":
    build()
