# SVG figures for the paper, in the dark style of the explainer video.
import math

BG = "#0f1117"; FG = "#e8e8e8"; DIM = "#8a8f98"; Y = "#f5c542"; G = "#7cc66a"
B = "#5ab0e8"; R = "#e86a5a"; P = "#b48ce8"
FONT = 'font-family="Cambria, Georgia, serif"'

def svg(w, h, inner):
    return (f'<svg viewBox="0 0 {w} {h}" width="100%" xmlns="http://www.w3.org/2000/svg" {FONT}>'
            f'<rect width="{w}" height="{h}" rx="10" fill="{BG}"/>{inner}</svg>')

def t(x, y, s, c=FG, size=14, anchor="start", extra=""):
    return f'<text x="{x}" y="{y}" fill="{c}" font-size="{size}" text-anchor="{anchor}" {extra}>{s}</text>'

def star(cx, cy, r=9, c=Y):
    pts = []
    for i in range(10):
        a = -math.pi / 2 + i * math.pi / 5
        rr = r if i % 2 == 0 else r * 0.45
        pts.append(f"{cx + rr * math.cos(a):.1f},{cy + rr * math.sin(a):.1f}")
    return f'<polygon points="{" ".join(pts)}" fill="{c}"/>'

def line(x1, y1, x2, y2, c=FG, w=1.5, extra=""):
    return f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{c}" stroke-width="{w}" {extra}/>'

# ---------- Figure 1: the toy oracle approximation ĝ_t(2) ----------
def fig_toy():
    o = []
    o.append(t(20, 30, "all 2-state machines, run in parallel", FG, 16))
    halts = [("M₁", 1), ("M₂", 3), ("M₃", 6), ("M₄", None)]
    T = 10
    for i, (nm, h) in enumerate(halts):
        y = 60 + i * 46
        col = G if h else FG
        o.append(t(20, y + 15, nm, col, 17))
        for k in range(T):
            filled = h is None or k < h
            o.append(f'<rect x="{60 + k * 22}" y="{y}" width="20" height="20" fill="{"#9a9a9a" if filled else "none"}" stroke="#555"/>')
        o.append(t(60, y + 36, f"halts at {h}" if h else "never halts", G if h else DIM, 12))
    # staircase of ĝ_t(2)
    X0, Y0, W, H = 340, 240, 420, 180
    o.append(line(X0, Y0, X0 + W, Y0, DIM)); o.append(line(X0, Y0, X0, Y0 - H, DIM))
    sx = W / 10; sy = H / 7
    for k in range(0, 11, 2): o.append(t(X0 + k * sx, Y0 + 16, k, DIM, 11, "middle"))
    for k in range(0, 7, 2): o.append(t(X0 - 8, Y0 - k * sy + 4, k, DIM, 11, "end"))
    o.append(t(X0 + W, Y0 + 32, "round t", DIM, 12, "end"))
    o.append(line(X0, Y0, X0 + 7 * sx, Y0 - 7 * sy, DIM, 1, 'stroke-dasharray="4 4"'))
    o.append(t(X0 + 7 * sx - 4, Y0 - 7 * sy + 14, "y = t", DIM, 12, "end"))
    def g(tt): return max([h for _, h in halts if h and h <= tt] or [0])
    pts = []
    for tt in range(0, 11):
        pts += [(tt, g(tt)), (tt + 1, g(tt))]
    pts = pts[:-1]
    o.append('<polyline fill="none" stroke="%s" stroke-width="3" points="%s"/>' % (B, " ".join(f"{X0 + a * sx:.1f},{Y0 - b * sy:.1f}" for a, b in pts)))
    o.append(line(X0, Y0 - 6 * sy, X0 + W, Y0 - 6 * sy, Y, 1, 'stroke-dasharray="2 5"'))
    o.append(t(X0 + W - 4, Y0 - 6 * sy - 6, "BB(2) = 6", Y, 13, "end"))
    o.append(t(X0 + 10, Y0 - H - 4, "ĝₜ(2): best halting time seen so far", B, 15))
    for tt in (1, 3, 6):
        o.append(star(X0 + tt * sx, Y0 - g(tt) * sy, 8))
    o.append(t(20, 268, "each ★ = the record improves", Y, 13))
    return svg(800, 280, "".join(o))

# ---------- Figure 2: V_t below the diagonal, last change t1 ----------
def fig_vt():
    o = []
    X0, Y0, W, H = 70, 250, 640, 200
    o.append(line(X0, Y0, X0 + W, Y0, DIM)); o.append(line(X0, Y0, X0, Y0 - H, DIM))
    o.append(line(X0, Y0, X0 + 230, Y0 - 230 * H / 200 * 0.85, DIM, 1, 'stroke-dasharray="4 4"'))
    o.append(t(X0 + 200, Y0 - 175, "y = t", DIM, 13))
    # step function V_t (in pixels)
    steps = [(0, 0), (40, 30), (95, 60), (130, 25), (175, 110), (240, 110), (300, 160), (640, 160)]
    pts = []
    for (a, b), (c, _) in zip(steps, steps[1:]):
        pts += [(a, b), (c, b)]
    o.append('<polyline fill="none" stroke="%s" stroke-width="3" points="%s"/>' % (B, " ".join(f"{X0 + a},{Y0 - b}" for a, b in pts)))
    for a, b in steps[1:-1]:
        if a in (40, 95, 130, 175, 300): o.append(star(X0 + a, Y0 - b - 14, 8))
    o.append(line(X0, Y0 - 160, X0 + W, Y0 - 160, Y, 1, 'stroke-dasharray="2 5"'))
    o.append(t(X0 + W - 4, Y0 - 168, "G(N)", Y, 15, "end"))
    o.append(line(X0 + 300, Y0, X0 + 300, Y0 - 160, G, 1.5, 'stroke-dasharray="3 3"'))
    o.append(t(X0 + 300, Y0 + 18, "t₁ = last change", G, 13, "middle"))
    o.append(t(X0 + 330, Y0 - 100, "G(N) = Vₜ₁ ≤ t₁ &lt; time of the last beep", FG, 15))
    o.append(t(X0 + 330, Y0 - 78, "after t₁ the value never changes: no more beeps", DIM, 13))
    o.append(t(X0 + 6, 28, "Vₜ = ĝₜ iterated ĝₜ(N) times on N", B, 15))
    o.append(t(X0 + 6, 48, "★ = beep (Vₜ ≠ Vₜ₋₁); the curve may also go down", Y, 13))
    o.append(t(X0 + W, Y0 + 18, "round t", DIM, 12, "end"))
    return svg(780, 285, "".join(o))

# ---------- Figure 3: the machine's structure ----------
def box(x, y, w, h, c, title, sub=""):
    s = f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="10" fill="none" stroke="{c}" stroke-width="2.5"/>'
    s += t(x + w / 2, y + h / 2 - (4 if sub else -5), title, c, 17, "middle")
    if sub: s += t(x + w / 2, y + h / 2 + 16, sub, DIM, 12, "middle")
    return s

def arrow(x1, y1, x2, y2, c=FG, lab="", lx=0, ly=-8):
    s = line(x1, y1, x2, y2, c, 2, 'marker-end="url(#ah)"')
    if lab: s += t((x1 + x2) / 2 + lx, (y1 + y2) / 2 + ly, lab, c, 12, "middle")
    return s

DEFS = f'<defs><marker id="ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M0,0 L10,5 L0,10 z" fill="{FG}"/></marker></defs>'

def fig_machine():
    o = [DEFS]
    o.append(box(20, 70, 170, 80, P, "writer", "n + 58 states"))
    o.append(box(280, 70, 220, 80, B, "body: one round", "340 states"))
    o.append(box(590, 30, 160, 60, Y, "beep  (OI)", "1 state"))
    o.append(box(590, 130, 160, 60, FG, "back  (OJ)", "1 state"))
    o.append(arrow(190, 110, 278, 110, FG, "tape ready"))
    o.append(arrow(500, 92, 588, 62, Y, "flag = 1", 0, -10))
    o.append(arrow(588, 162, 502, 128, FG, ""))
    o.append(f'<path d="M 360 150 C 360 215, 440 215, 440 152" fill="none" stroke="{FG}" stroke-width="2" marker-end="url(#ah)"/>')
    o.append(t(400, 222, "flag = 0: next round", FG, 12, "middle"))
    o.append(line(670, 90, 670, 128, FG, 2, 'marker-end="url(#ah)"'))
    o.append(t(20, 30, "N = n + 400 states in total", FG, 16))
    o.append(t(20, 225, "first action: N := n + 4·10²", DIM, 13))
    return svg(780, 240, "".join(o))

# ---------- Figure 4: the tape ----------
def fig_tape():
    o = []
    cells = ([("1", Y, "marker")] + [(b, B, "path") for b in "1011"] + [("0", "#333", "gap")] * 6
             + [(b, G, "reg") for b in "1110"] + [(b, P, "reg") for b in "10"] + [(b, G, "reg") for b in "11110"]
             + [(b, P, "reg") for b in "110"])
    x0, y0, cw = 20, 70, 30
    for i, (s, c, _) in enumerate(cells):
        o.append(f'<rect x="{x0 + i * cw}" y="{y0}" width="{cw - 2}" height="34" fill="{c if s == "1" else "none"}" fill-opacity="0.35" stroke="{c}"/>')
        o.append(t(x0 + i * cw + cw / 2 - 1, y0 + 23, s, FG, 15, "middle"))
    def brace(i, j, lab, c):
        a, b = x0 + i * cw, x0 + j * cw - 2
        return (f'<path d="M{a},{y0 + 44} v8 H{b} v-8" fill="none" stroke="{c}"/>'
                + t((a + b) / 2, y0 + 72, lab, c, 13, "middle"))
    o.append(brace(0, 1, "marker", Y))
    o.append(brace(1, 5, "instruction pointer", B))
    o.append(brace(5, 11, "gap", DIM))
    o.append(brace(11, 15, "x = 2", G))
    o.append(brace(15, 17, "y = 0", P))
    o.append(brace(17, 22, "z = 3", G))
    o.append(brace(22, 25, "w = 1", P))
    o.append(t(20, 30, "the tape: the program counter is written on the tape, registers in unary", FG, 15))
    o.append(t(20, 52, "register value v = block 1^(v+1) 0; the finite control only knows the program", DIM, 13))
    return svg(800, 160, "".join(o))

# ---------- Figure 5: the program tree / DAG ----------
def fig_tree():
    o = [DEFS]
    nodes = {"root": (390, 50), "a": (230, 120), "b": (550, 120), "c": (150, 190), "d": (310, 190),
             "e": (470, 190), "f": (630, 190)}
    edges = [("root", "a", "0"), ("root", "b", "1"), ("a", "c", "0"), ("a", "d", "1"), ("b", "e", "0"), ("b", "f", "1")]
    hot = {("root", "a"), ("a", "d")}
    for u, v, l in edges:
        (x1, y1), (x2, y2) = nodes[u], nodes[v]
        c = G if (u, v) in hot else "#666"
        o.append(line(x1, y1, x2, y2, c, 3 if c == G else 1.5))
        o.append(t((x1 + x2) / 2 + (-10 if l == "0" else 10), (y1 + y2) / 2, l, c, 12, "middle"))
    for k, (x, y) in nodes.items():
        c = G if k in ("root", "a", "d") else "#888"
        o.append(f'<circle cx="{x}" cy="{y}" r="17" fill="{BG}" stroke="{c}" stroke-width="2.5"/>')
    leaves = {"c": "inc x", "d": "dnz y", "e": "dnz y", "f": "break"}
    for k, s in leaves.items():
        x, y = nodes[k]
        o.append(t(x, y + 40, s, Y if k == "d" else FG, 14, "middle"))
    o.append(f'<path d="M 325 207 C 380 260, 430 260, 458 210" fill="none" stroke="{B}" stroke-width="1.5" stroke-dasharray="4 3"/>')
    o.append(t(392, 268, "equal subtrees are one state (DAG)", B, 12, "middle"))
    o.append(t(20, 30, "program = binary tree; pointer = path 0,1 (green)", FG, 15))
    o.append(t(20, 268, "252 distinct nodes = 252 states", DIM, 13))
    return svg(780, 285, "".join(o))

# ---------- Figure 6: state budget ----------
def fig_budget():
    parts = [("writer, straight", 38, P), ("writer loop", 20, "#d9a2f0"), ("program DAG", 252, B),
             ("register chains", 50, G), ("framework", 38, "#4a9a8a"), ("beep", 2, Y)]
    o = []; x = 20; W = 740
    for nm, v, c in parts:
        w = W * v / 400
        o.append(f'<rect x="{x}" y="50" width="{w}" height="40" fill="{c}"/>')
        if w > 40: o.append(t(x + w / 2, 75, v, BG, 14, "middle", 'font-weight="bold"'))
        x += w
    lx = 20
    for nm, v, c in parts:
        o.append(f'<rect x="{lx}" y="108" width="12" height="12" fill="{c}"/>')
        o.append(t(lx + 17, 119, f"{nm} ({v})", FG, 12)); lx += 125
    o.append(t(20, 32, "where the 400 states go (n = 0)", FG, 15))
    return svg(780, 135, "".join(o))

# ---------- Figure 7: history of N0 (log scale) ----------
def fig_history():
    data = [("explicit codes", 275895487240), ("dedup", 139247512), ("answer bound", 112607096),
            ("specialised", 137781), ("primitives", 57122), ("blocks", 8640), ("compiler", 5120),
            ("tuning", 4608), ("pre-load", 4312), ("IP backend", 539), ("gap", 507), ("dyn. gap", 468),
            ("loop writer", 432), ("STEP", 425), ("PRE", 405), ("FT", 400)]
    o = []
    X0, Y0, W, H = 70, 250, 690, 200
    lo, hi = 2, 12
    def yy(v): return Y0 - (math.log10(v) - lo) / (hi - lo) * H
    for e in range(lo, hi + 1, 2):
        o.append(line(X0, yy(10 ** e), X0 + W, yy(10 ** e), "#2a2e36", 1))
        o.append(t(X0 - 8, yy(10 ** e) + 4, f"10{''.join('⁰¹²³⁴⁵⁶⁷⁸⁹'[int(d)] for d in str(e))}", DIM, 12, "end"))
    n = len(data); sx = W / (n - 1)
    o.append('<polyline fill="none" stroke="%s" stroke-width="2.5" points="%s"/>' % (B, " ".join(f"{X0 + i * sx:.1f},{yy(v):.1f}" for i, (_, v) in enumerate(data))))
    for i, (nm, v) in enumerate(data):
        x, y = X0 + i * sx, yy(v)
        o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4" fill="{Y if i == n - 1 else B}"/>')
        o.append(f'<text transform="translate({x:.1f},{Y0 + 12}) rotate(40)" fill="{DIM}" font-size="10">{nm}</text>')
    o.append(t(X0 + W, yy(400) - 12, "400", Y, 16, "end"))
    o.append(t(X0 + 4, yy(275895487240) - 8, "2.8·10¹¹", FG, 12))
    o.append(t(20, 28, "the threshold N₀ over the project (log scale)", FG, 15))
    return svg(780, 320, "".join(o))

FIGS = {"TOY": fig_toy, "VT": fig_vt, "MACHINE": fig_machine, "TAPE": fig_tape,
        "TREE": fig_tree, "BUDGET": fig_budget, "HISTORY": fig_history}

# ---------- Figure: branching and pruning, three snapshots ----------
def _tree_panel(ox, title, states, sub=None, cap=""):
    # states: dict Mi -> "live" | "wait" | "pruned" | "true"
    o = [t(ox + 120, 26, title, Y, 15, "middle")]
    rx, ry = ox + 120, 62
    o.append(f'<rect x="{rx - 26}" y="{ry - 18}" width="52" height="34" rx="7" fill="none" stroke="{FG}" stroke-width="2"/>')
    o.append(t(rx, ry + 6, "S", FG, 17, "middle"))
    xs = [ox + 45 + i * 55 for i in range(4)]
    lab = {"M₁": "1", "M₂": "3", "M₃": "6", "M₄": "?"}
    for x, (m, st) in zip(xs, states.items()):
        c = {"live": G, "true": G, "wait": "#555", "pruned": R}[st]
        dash = 'stroke-dasharray="4 4"' if st == "pruned" else ""
        o.append(line(rx, ry + 16, x, 130, c, 3 if st in ("live", "true") else 1.5, dash))
        o.append(f'<circle cx="{x}" cy="146" r="16" fill="{c if st in ("live", "true") else BG}" fill-opacity="{0.85 if st in ("live","true") else 1}" stroke="{c}" stroke-width="2"/>')
        o.append(t(x, 151, m, BG if st in ("live", "true") else (R if st == "pruned" else DIM), 13, "middle"))
        o.append(t(x, 180, f"BB(2)={lab[m]}" if st != "wait" else "waiting", c if st != "wait" else DIM, 11, "middle"))
        if st == "pruned":
            o.append(line(x - 10, 136, x + 10, 156, R, 2.5)); o.append(line(x + 10, 136, x - 10, 156, R, 2.5))
    if sub:
        i, n_, c, kind = sub
        x = xs[i]
        for j in range(n_):
            cx = x - 24 + j * 24
            col = R if kind == "pruned" else (G if j == 1 else "#555")
            o.append(line(x, 162, cx, 214, col, 1.5, 'stroke-dasharray="4 4"' if kind == "pruned" else ""))
            o.append(f'<circle cx="{cx}" cy="222" r="9" fill="{BG}" stroke="{col}" stroke-width="1.5"/>')
        o.append(t(x, 252, c, R if kind == "pruned" else DIM, 11, "middle"))
    o.append(t(ox + 120, 280, cap, FG, 12, "middle"))
    return "".join(o)

def fig_prune():
    o = [_tree_panel(10, "round t = 1", {"M₁": "live", "M₂": "wait", "M₃": "wait", "M₄": "wait"},
                     (0, 3, "2nd query", "live"), "M₁ halted: branch [1] goes live"),
         _tree_panel(270, "round t = 3", {"M₁": "pruned", "M₂": "live", "M₃": "wait", "M₄": "wait"},
                     (0, 3, "whole subtree pruned", "pruned"), "M₂ halted later: [1] is pruned"),
         _tree_panel(530, "round t = 6", {"M₁": "pruned", "M₂": "pruned", "M₃": "true", "M₄": "wait"},
                     None, "champion halts: the true branch")]
    for x in (262, 522): o.append(line(x, 20, x, 290, "#2a2e36", 1))
    return svg(780, 300, "".join(o))

# ---------- Figure: the live tree is one path ----------
def fig_collapse():
    o = [DEFS]
    o.append(t(20, 28, "at every round, the live part of the tree is a single path: the run of S with answers ĝₜ", FG, 14))
    xs = [60, 200, 340, 480, 620]
    labs = ["start", "query k₁", "query k₂", "query k₃", "S halts"]
    for i, x in enumerate(xs):
        o.append(f'<circle cx="{x}" cy="90" r="15" fill="{G if i < 4 else Y}" fill-opacity="0.85"/>')
        o.append(t(x, 125, labs[i], FG, 12, "middle"))
        if i < 4:
            o.append(line(x + 15, 90, xs[i + 1] - 18, 90, G, 3, 'marker-end="url(#ah)"'))
        if 0 < i < 4:
            o.append(t((x + xs[i + 1]) / 2, 80, f"answer ĝₜ(k{'₁₂₃'[i - 1]})", B, 12, "middle"))
            for d in (-1, 1):
                o.append(line(x, 105, x + d * 30, 150, "#444", 1, 'stroke-dasharray="3 3"'))
                o.append(f'<circle cx="{x + d * 30}" cy="156" r="6" fill="{BG}" stroke="#555"/>')
    o.append(star(620, 60, 11))
    o.append(t(640, 64, "beep (new answer list)", Y, 12))
    o.append(t(20, 185, "grey: branches that are not yet active or already pruned. They never need to be stored:", DIM, 12))
    o.append(t(20, 202, "a branch is active exactly when each of its answers equals ĝₜ(k) for its query k.", DIM, 12))
    return svg(780, 215, "".join(o))

FIGS.update({"PRUNE": fig_prune, "COLLAPSE": fig_collapse})
