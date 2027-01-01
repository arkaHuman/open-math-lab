"""Draw the four planes in the worked example. Requires ReportLab."""
from pathlib import Path

from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor, white

U, V, D, E = (1, 0), (0, 1), (1, 1), (1, 2)
internal = [(U, V), (V, E), (U, D), (D, E)]
links = {(0, 1): U, (2, 3): U, (0, 2): V, (1, 3): V, (0, 3): E, (1, 2): E}
a, b = (0, 0, 0), (1, 1, 0)


def adjacent(p, q):
    i, x, y = p
    j, u, v = q
    choices = internal[i] if i == j else [links[min(i, j), max(i, j)]]
    return p != q and any(((u-x)*dy - (v-y)*dx) % 3 == 0 for dx, dy in choices)


def draw():
    pdf = Canvas(str(Path(__file__).with_name("planes.pdf")),
                 pagesize=(440, 120), invariant=1)
    pdf.setTitle("Common red neighbors in four affine planes")
    pdf.setAuthor("Open Math Lab")
    ink, teal, orange, pale, rule = map(HexColor, [
        "#132D47", "#08796D", "#B84D19", "#F3F7F9", "#C2D0DA"])
    counts = []
    for i in range(4):
        left = 111 * i
        pdf.setFillColor(pale)
        pdf.roundRect(left, 23, 107, 96, 5, fill=1, stroke=0)
        pdf.setFillColor(ink)
        pdf.setFont("Helvetica-Bold", 9)
        pdf.drawCentredString(left+53.5, 105, "Copy %d" % i)
        pdf.setStrokeColor(rule)
        pdf.setLineWidth(.5)
        for j in range(3):
            pdf.line(left+27.5+j*26, 37, left+27.5+j*26, 89)
            pdf.line(left+27.5, 37+j*26, left+79.5, 37+j*26)
        count = 0
        for x in range(3):
            for y in range(3):
                p = i, x, y
                ax, ay = left+27.5+x*26, 37+y*26
                hits = adjacent(p, a), adjacent(p, b)
                if p in (a, b):
                    pdf.setFillColor(ink)
                    pdf.circle(ax, ay, 7, fill=1, stroke=0)
                    pdf.setFillColor(white)
                    pdf.setFont("Helvetica-Bold", 9)
                    pdf.drawCentredString(ax, ay-3, "A" if p == a else "B")
                elif all(hits):
                    pdf.setFillColor(ink)
                    pdf.rect(ax-4.3, ay-4.3, 8.6, 8.6, fill=1, stroke=0)
                    count += 1
                elif hits[0]:
                    pdf.setFillColor(teal)
                    pdf.circle(ax, ay, 4.5, fill=1, stroke=0)
                elif hits[1]:
                    pdf.setStrokeColor(orange)
                    pdf.setLineWidth(1.8)
                    pdf.circle(ax, ay, 4, fill=0, stroke=1)
                else:
                    pdf.setFillColor(rule)
                    pdf.circle(ax, ay, 2.4, fill=1, stroke=0)
        counts.append(count)
    assert adjacent(a, b) and counts == [2, 0, 1, 1]
    pdf.setFillColor(teal)
    pdf.circle(16, 9, 4.5, fill=1, stroke=0)
    pdf.setStrokeColor(orange)
    pdf.setLineWidth(1.8)
    pdf.circle(121, 9, 4, fill=0, stroke=1)
    pdf.setFillColor(ink)
    pdf.rect(219, 5, 8, 8, fill=1, stroke=0)
    pdf.setFillColor(rule)
    pdf.circle(352, 9, 2.4, fill=1, stroke=0)
    pdf.setFillColor(ink)
    pdf.setFont("Helvetica", 9.2)
    for x, name in [(26, "A only"), (131, "B only"), (234, "Both A and B"), (362, "Neither")]:
        pdf.drawString(x, 6, name)
    pdf.showPage()
    pdf.save()


if __name__ == "__main__":
    draw()
