#!/usr/bin/env python3
"""chapters/ をつないで NS_P14_SHARP_PROOF_V07_JA.md と PDF を作る。pandoc と xelatex が必要。"""
import pathlib, re, subprocess

OUT = pathlib.Path(__file__).resolve().parents[1]
BUILD = OUT / "build"
STEM = "NS_P14_SHARP_PROOF_V07_JA"
TITLE = "数値半群の接錐のBetti数と区間補完"
META = "日本語証明原稿 V07　2026年12月23日"
HEADER = r"""\XeTeXlinebreaklocale "ja"
\XeTeXlinebreakskip=0pt plus 0.15em
\setlength{\emergencystretch}{3em}
\AtBeginDocument{\hypersetup{breaklinks=true}}
\usepackage{float}\floatplacement{figure}{htbp}
\renewcommand{\figurename}{}\usepackage{caption}\captionsetup{labelformat=empty,font=small}
\renewcommand{\contentsname}{目次}
\let\oldquote\quote\let\endoldquote\endquote
\usepackage{framed}\renewenvironment{quote}{\begin{leftbar}}{\end{leftbar}}
"""


def main():
    BUILD.mkdir(exist_ok=True)
    body = "\n".join(p.read_text().rstrip() + "\n" for p in sorted((OUT / "chapters").glob("*.md")))
    md = OUT / f"{STEM}.md"
    md.write_text(f"# {TITLE}\n\n{META}\n\n{body}")
    (BUILD / "header.tex").write_text(HEADER)
    src = re.sub(r"\(figures/(\w+)\.png\)", lambda m: f"({OUT}/figures/{m[1]}.pdf)", body)
    (BUILD / "body.md").write_text(src)
    subprocess.run(["pandoc", str(BUILD / "body.md"), "--standalone", "--from=markdown+tex_math_single_backslash-fancy_lists",
                    "--to=latex", "--toc", "--toc-depth=2", "-M", f"title={TITLE}", "-M", f"date={META}",
                    "-V", "documentclass=article", "-V", "fontsize=11pt", "-V", "papersize=a4", "-V", "geometry:margin=25mm",
                    "-V", "mainfont=Noto Serif CJK JP", "-V", "mainfontoptions=ItalicFont=Noto Sans CJK JP", "-V", "mainfontoptions=BoldFont=Noto Serif CJK JP Bold", "-V", "monofont=Noto Sans Mono CJK JP", "-V", "colorlinks=true",
                    "-H", str(BUILD / "header.tex"), "-o", str(BUILD / f"{STEM}.tex")], check=True)
    for _ in range(2):
        r = subprocess.run(["xelatex", "-interaction=nonstopmode", "-halt-on-error", f"{STEM}.tex"], cwd=BUILD, capture_output=True, text=True)
        if r.returncode:
            raise SystemExit(r.stdout[-4000:])
    log = (BUILD / f"{STEM}.log").read_text(errors="replace")
    pages = re.search(r"\((\d+) pages", log)[1]
    print(pages, "pages; missing glyphs", log.count("Missing character:"), "; overfull", re.findall(r"Overfull \\hbox \((\d+)", log))


if __name__ == "__main__":
    main()
