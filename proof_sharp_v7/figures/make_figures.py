#!/usr/bin/env python3
"""V07 の図1–5を TikZ から作る（PDF と PNG）。xelatex と pdftoppm が必要。"""
import pathlib, subprocess, tempfile, shutil

HERE = pathlib.Path(__file__).resolve().parent
HEAD = r"""\documentclass[tikz,border=4pt]{standalone}
\usepackage{fontspec}\setmainfont{Noto Serif CJK JP}
\usepackage{amsmath,amssymb}
\usetikzlibrary{arrows.meta,patterns,positioning}
\definecolor{ink}{HTML}{22313F}\definecolor{live}{HTML}{1F6F8B}
\definecolor{dead}{HTML}{C0392B}\definecolor{soft}{HTML}{E8EEF1}
\definecolor{mid}{HTML}{A9C5D0}\definecolor{warm}{HTML}{F0C27B}
\begin{document}\begin{tikzpicture}[color=ink]
"""
TAIL = "\\end{tikzpicture}\\end{document}\n"


def orders(gens, top):
    o = [0] + [-1] * top
    for n in range(1, top + 1):
        o[n] = max((o[n - g] + 1 for g in gens if n >= g and o[n - g] >= 0), default=-1)
    return o


def fig1():
    out = []
    top = 24
    for gens, y, name in [((6, 7, 9, 10), 1.5, "S"), ((6, 7, 8, 9, 10), 0, r"\widetilde S")]:
        out.append(rf"\node[left] at (-0.35,{y}) {{${name}$}};\draw[mid] (0,{y})--({top*.55},{y});")
        for n, v in enumerate(orders(gens, top)):
            x = n * .55
            if v >= 0:
                fill = "live" if n in gens else "ink"
                out.append(rf"\fill[{fill}] ({x},{y}) circle(.1);\node[above=2pt,font=\scriptsize] at ({x},{y}) {{{v}}};")
            else:
                out.append(rf"\draw[mid,fill=white] ({x},{y}) circle(.1);")
            if y == 0:
                out.append(rf"\node[below=4pt,font=\scriptsize,text=ink!60] at ({x},{y}) {{{n}}};")
    return "\n".join(out)


def fig2():
    return r"""
\tikzset{b/.style={draw=live,rounded corners=2pt,align=center,font=\small,fill=soft,inner sep=5pt}}
\node[b] (s) at (0,0) {数値半群 $S$（重複度 $m$，幅 $w$）};
\node[b] (w) at (-4.6,-1.6) {広い幅 $w\ge m-1$\\$x$ だけで割る};
\node[b] (n) at (3.6,-1.6) {狭い幅 $w\le m-2$\\$x$ と $v$ で割る};
\node[b] (h) at (-4.6,-3.5) {ジャンプの層\\$\Rightarrow$ 数列 $H_t$（3.1--3.4節）};
\node[b] (c) at (3.6,-3.5) {コアと階段，$P$ と $R$\\定理 4.6};
\node[b] (r) at (-4.6,-5.4) {数値不等式\\（3.6--3.8節）};
\node[b] (e3) at (0.2,-5.4) {$e=3$\\第5章};
\node[b] (e4) at (3.6,-5.4) {$e=4$\\第6章};
\node[b] (e5) at (7.0,-5.4) {$e\ge5$\\第7章};
\node[b,fill=warm!45,draw=warm!80!black] (l) at (-0.5,-2.55) {調和評価\\補題 2.4};
\node[b,fill=white] (t) at (0,-7.1) {左辺の上界 $\le$ 右辺の公式（命題 2.2） $\Rightarrow$ 定理 1.1};
\begin{scope}[-{Stealth},ink!70]
\draw (s)--(w);\draw (s)--(n);\draw (w)--(h);\draw (n)--(c);\draw (h)--(r);
\draw (c)--(e3);\draw (c)--(e4);\draw (c)--(e5);
\draw[dashed] (l)--(h);\draw[dashed] (l)--(c);
\draw (r)--(t);\draw (e3)--(t);\draw (e4)--(t);\draw (e5)--(t);
\end{scope}"""


def fig3():
    o = orders((5, 6, 13), 45)
    out = [r"\draw[-{Stealth}] (-.4,0)--(6.6,0) node[right,font=\small]{$n$};",
           r"\draw[-{Stealth}] (-.4,0)--(-.4,5.2) node[above,font=\small]{位数};"]
    for k in range(1, 8):
        out.append(rf"\node[left,font=\scriptsize] at (-.4,{k*.65}) {{{k}}};\draw[soft] (-.4,{k*.65})--(6.2,{k*.65});")
    for start, col, lab, dy in [(13, "live", r"剰余3：$13+5n$", -1), (19, "ink", r"剰余4：$19+5n$", 1)]:
        pts = [(i * 1.4, o[start + 5 * i] * .65, start + 5 * i) for i in range(5)]
        for (x, y, s), (x2, y2, s2) in zip(pts, pts[1:]):
            jump = o[s2] - o[s] >= 2
            out.append(rf"\draw[{'dead,densely dotted,very thick' if jump else col+',thick'}] ({x},{y})--({x2},{y2});")
        for x, y, s in pts:
            pos = "below right" if dy < 0 else "above left"
            out.append(rf"\fill[{col}] ({x},{y}) circle(.07);\node[{pos},inner sep=2pt,font=\scriptsize,text={col}] at ({x},{y}) {{{s}}};")
        x, y, _ = pts[-1]
        out.append(rf"\node[right=4pt,font=\small,text={col}] at ({x+.35},{y}) {{{lab}}};")
    return "\n".join(out)


def _grid(ox, w, h, title):
    out = [rf"\draw[-{{Stealth}}] ({ox},0)--({ox+w+.6},0) node[right,font=\small]{{$L$}};",
           rf"\draw[-{{Stealth}}] ({ox},0)--({ox},{h+.6}) node[above,font=\small]{{$K$}};",
           rf"\node[font=\small] at ({ox+w/2},-1.0) {{{title}}};"]
    out += [rf"\node[below,font=\scriptsize] at ({ox+i+.5},0) {{{i}}};" for i in range(w)]
    out += [rf"\node[left,font=\scriptsize] at ({ox},{i+.5}) {{{i}}};" for i in range(h)]
    return out


def fig4():
    out = _grid(0, 4, 4, r"$\langle6,7,9,10\rangle$，剰余2")
    out.append(r"\fill[soft] (1,0)--(4,0)--(4,4)--(0,4)--(0,1)--(1,1)--cycle;")
    out.append(r"\fill[pattern=north east lines,pattern color=dead!70] (0,1) rectangle (4,4);")
    out.append(r"\draw[live,very thick] (0,4)--(0,1)--(1,1)--(1,0)--(4,0);\draw[dead,thick] (0,1)--(4,1);")
    out.append(r"\fill[live] (1.5,.4) circle(.09);\node[font=\small] at (1.5,.72){$y^2$};")
    out.append(r"\fill[dead] (.5,1.4) circle(.09);\node[font=\small,fill=white,inner sep=1pt] at (.5,1.75){$z^2$};")
    ox = 6.4
    out += _grid(ox, 4, 4, r"$\langle8,9,14\rangle$，剰余0")
    out.append(rf"\fill[soft] ({ox},0) rectangle ({ox+4},4);")
    out.append(rf"\fill[pattern=north east lines,pattern color=dead!70] ({ox+1},2)--({ox+4},2)--({ox+4},4)--({ox},4)--({ox},3)--({ox+1},3)--cycle;")
    out.append(rf"\draw[live,very thick] ({ox},4)--({ox},0)--({ox+4},0);")
    out.append(rf"\draw[dead,thick] ({ox},3)--({ox+1},3)--({ox+1},2)--({ox+4},2);")
    out.append(rf"\fill[live] ({ox+.5},.4) circle(.09);\node[font=\small] at ({ox+.5},.72){{$1$}};")
    out.append(rf"\fill[dead!35] ({ox+.06},2.04) rectangle ({ox+.96},2.96);\node[font=\small] at ({ox+.5},2.5){{$v^2$}};")
    out.append(rf"\node[font=\small,fill=white,inner sep=1pt] at ({ox+1.5},2.5){{$xv^2$}};\node[font=\small,fill=white,inner sep=1pt] at ({ox+.5},3.5){{$v^3$}};")
    return "\n".join(out)


def fig5():
    out = []
    c = .52
    names = {}
    def cell(e, u):
        q = e - 2
        if u < e - 1: return None
        if u == e - 1: return "ap"
        if e == 3: return "e3"
        if e == 4: return "small" if u <= 8 else "gen"
        if u == e: return "hole"
        if e == 5: return "small" if u <= 7 else "gen"
        return "dense" if u <= 2 * e - 3 else "gen"
    col = {"ap": "mid", "e3": "soft", "hole": "live!55", "dense": "live!25", "gen": "soft", "small": "warm"}
    for e in range(3, 13):
        for u in range(2, 25):
            k = cell(e, u)
            if k: out.append(rf"\draw[white,fill={col[k]}] ({u*c},{-e*c}) rectangle +({c},{-c});")
        out.append(rf"\node[left,font=\scriptsize] at ({2*c},{-(e+.5)*c}) {{{e}}};")
    for u in range(2, 25):
        out.append(rf"\node[above,font=\scriptsize] at ({(u+.5)*c},{-3*c}) {{{u}}};")
    out.append(rf"\node[left] at ({1*c},{-8*c}) {{$e$}};\node[above] at ({13*c},{-2.1*c}) {{$u$}};")
    leg = [("mid", "算術列（補題 5.1）"), ("live!55", "一つ欠ける（補題 7.2）"), ("live!25", "密（補題 7.4）"),
           ("soft", "一般の評価（5.3, 6.3, 7.3, 7.4節）"), ("warm", "小さい幅（6.4, 6.5, 7.4節）")]
    x = 2 * c
    for i, (k, s) in enumerate(leg):
        yy = -13.7 * c - (i // 3) * .55; xx = x + (i % 3) * 4.3
        out.append(rf"\draw[fill={k},draw=ink!30] ({xx},{yy}) rectangle +(.32,-.26);\node[right,font=\scriptsize] at ({xx+.35},{yy-.13}) {{{s}}};")
    return "\n".join(out)


for name, f in [("fig1_semigroup", fig1), ("fig2_map", fig2), ("fig3_jump", fig3), ("fig4_stairs", fig4), ("fig5_cover", fig5)]:
    with tempfile.TemporaryDirectory() as d:
        (pathlib.Path(d) / "f.tex").write_text(HEAD + f() + TAIL)
        r = subprocess.run(["xelatex", "-interaction=nonstopmode", "-halt-on-error", "f.tex"], cwd=d, capture_output=True, text=True)
        if r.returncode:
            raise SystemExit(name + r.stdout[-1500:])
        shutil.copy(f"{d}/f.pdf", HERE / f"{name}.pdf")
        subprocess.run(["pdftoppm", "-r", "200", "-png", "-singlefile", f"{d}/f.pdf", str(HERE / name)], check=True)
    print("ok", name)
