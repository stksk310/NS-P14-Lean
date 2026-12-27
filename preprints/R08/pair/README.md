# NS-P14 · R08 supplement · Comparing the two exceptional monomial curves

[English proof (PDF)](NS-P14-R08-Pair.pdf) · [LaTeX](NS-P14-R08-Pair.tex) · [R08 Omissions at the cited revision](https://github.com/stksk310/NS-P14-Lean/blob/4218327181f3ff5062bcdaab0e453e71818551fe/preprints/R08/NS-P14-R08-Omissions.pdf)

This research note supplements R08. The original edition remains at commit `4218327181f3ff5062bcdaab0e453e71818551fe`. The ZIP contains the note, its complete source, the four verification programs and their transcripts, this file and a SHA-256 manifest.

## 結果

添字区間は $[0,L]$ で、$L$ は公差の歩数。$A$ は $\{2,5,6,7\}$、$B$ は $\{3,4,6,7\}$ を除いた配置。比較対象は数値半群環またはその接錐。$c_i$ は全 Betti 多項式を $1+z$ で割ったときの $z^i$ の係数。

* **最適値**　$L\ge 12$ で $A$ が $B$ を上回るのは $c_{L-10}$ だけ。差は $\binom{L-6}{4}-(L-9)$。通常の Betti 数では隣接する2項がこの差だけ増える。両配置の最適値は同じ $m=2L+1$、公差1で実現できる。最適値については $L=11$ にも一般定理が適用できる。
* **同じ重複度での比較**　表示した向きで $L\ge 12$、$m>L$、正の公差 $b$、$\gcd(m,b)=1$ を固定すると全ランクで $A\ge B$。全項が等しいのは $m=L+1,L+2,L+3$。最初に差が出る $m=L+4$ では Betti 多項式の差が $z^{L-10}(1+z)^6$。$L=11$、$m=13,14$ では逆転する。固定値の比較で反転を自由に適用する主張は含まない。
* **4欠損の極大値**　$2I=[0,2L]$、$L\ge15$ で R08 の定理1.3と合わせると、極大な多項式は最良ブロックと $A$ の二つ。両者はランクの成分ごとの順序で比較不能。例外2配置の比較自体は R08 の有限分類に依存しない。
* **統一**　定理1.3で $4a$ 欠損の2族の差を求め、命題6.1で3区間という条件のもと、この2族を特徴づけた。定理6.2では $A$ 型からもう1項除いた $4a+1$ 欠損の線形ストランドを計算し、それぞれ同じ長さ・欠損数の最良ブロックと比較した。5欠損以上の全配置に対する最大性は未解決。

## Reproduction

Use pdfLaTeX with the packages listed in the source. Three runs in a fresh directory were used for the PDF. Run the checks from the extracted directory with CPython 3.11 or later and assertions enabled. The tests use only the standard library. The two integral elimination runs may take several minutes. The recorded environment was Python 3.12.14 and pdfTeX 1.40.26.

```sh
sha256sum -c SHA256SUMS
mkdir -p build
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory=build NS-P14-R08-Pair.tex || exit 1
done
for test in verify_boundaries verify_pair verify_cut verify_runs
do
  python3 -B "$test.py" > "build/$test.txt" || exit 1
  diff -u "$test.txt" "build/$test.txt" || exit 1
done
```

| Program | What it checks |
| --- | --- |
| `verify_pair.py` | Direct linear Koszul differentials after reduction by the first letter, using integral unit pivots on both lists for four omissions at lengths 11–17 and eight at 20–22. A separate arithmetic test covers 600 parameter pairs. |
| `verify_cut.py` | Direct elimination by output offset for every cutoff from $L+1$ to $2L+1$. The 3,922 rank comparisons use characteristic 2 for four omissions at lengths 12–19 and eight at 24–25, plus characteristics 3 and 101 for four at 12–16. |
| `verify_boundaries.py` | Integral checks for $L=11$ and $12\le m\le18$, the first strict comparison on 192 parameter pairs, and the block loss identity for $8\le h\le100$. |
| `verify_runs.py` | For $1\le a\le16$ enumerates 329,512 three-run lists at or below the proposed start at the threshold lengths. Checks the rank gains on 16,896 triples. Tests the extra-omission strand by integral elimination at five omissions for lengths 13–18 and nine for 22–23. |

These are finite cross-checks. The uniform comparison proofs in the note are characteristic-free. The small reversal at length 11 includes a separate integer computation. The supplement is an AI-assisted research draft awaiting independent mathematical review. It has no Lean certification. The R08 manuscript and Lean sources are unchanged.
