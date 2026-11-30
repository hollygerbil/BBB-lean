# Builds paper/BBB400.html from body.html + the machine table, then prints it to PDF with
# headless Chrome:  python -X utf8 paper/make_pdf.py
import html, os, subprocess, pathlib
here = pathlib.Path(__file__).parent
tm = (here.parent / "machine" / "bbb400.txt").read_text().strip().split("_")
assert len(tm) == 400

def name(i):
    s = chr(65 + i % 26)
    return s if i < 26 else name(i // 26 - 1) + s

rows = []
for i, t in enumerate(tm):
    n = name(i)
    # split "1RB1LC" style cells: write, dir, next (variable length)
    j = 2
    while j < len(t) and t[j].isalpha() and t[j] not in "01": j += 1
    c0, c1 = t[:j], t[j:]
    def fmt(c):
        s = html.escape(c)
        return s.replace("OI", '<b class="bp">OI</b>') if c.endswith("OI") else s
    part = "writer" if i < 58 else ("body" if i < 398 else ("beep" if i == 398 else "back"))
    cls = ' class="beep"' if i == 398 else ""
    rows.append(f'<tr{cls}><td>{n}</td><td>{fmt(c0)}</td><td>{fmt(c1)}</td><td>{part}</td></tr>')
# four tables side by side per page group
chunks = [rows[k:k + 50] for k in range(0, 400, 50)]
tables = "".join(
    '<table class="tm"><tr><th>state</th><th>read 0</th><th>read 1</th><th></th></tr>'
    + "".join(c) + "</table>" for c in chunks)
oneline = "_<wbr>".join(tm)
body = (here / "body.html").read_text(encoding="utf8")
from figs import FIGS
for k, f in FIGS.items(): body = body.replace(f"@@FIG_{k}@@", f())
body = body.replace("@@TABLES@@", tables).replace("@@ONELINE@@", oneline)
out = here / "BBB400.html"
out.write_text(body, encoding="utf8")
chrome = r"C:\Program Files\Google\Chrome\Application\chrome.exe"
pdf = here / "BBB400.pdf"
subprocess.run([chrome, "--headless=new", "--disable-gpu", "--no-pdf-header-footer",
                f"--print-to-pdf={pdf.resolve()}", out.resolve().as_uri()], check=True)
print("wrote", pdf, pdf.stat().st_size)
