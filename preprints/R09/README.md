# NS-P14 R09 · Betti excess for incomplete arithmetic progressions

[English paper](NS-P14-R09.pdf) · [Single-file LaTeX](NS-P14-R09.tex) · [Paper and certificates](NS-P14-R09.zip) · [Preliminary growth note](NS-P14-Equation-Growth.zip) · [R08 Six](https://github.com/stksk310/NS-P14-Lean/blob/a47c87e32fb519deb82b5dd97f3e4f252c9c9344/preprints/R08/six/NS-P14-R08-Six.pdf)

This research draft continues the R08 papers. It includes new proofs and reproducible finite certificates. They have no Lean certification or independent human review. The new growth estimates are proved symbolically. The seven-omission results also use exact computations.

## 何を最大化したか

両端 $0,L$ を残し、$I+I=[0,2L]$ を満たす添字集合を考える。$t$ は欠損数、$L$ は公差の歩数、$h=L-t-1$。数値半群環と接錐の双方で、各配置の最適な Betti 多項式を比較する。比較の基準は連続欠損のうち最良のブロック。各配置での最適な多項式は $m=k_0 L+1$、$k_0\ge2$、公差は $m$ と互いに素な任意の正整数で達成される。

ランク $c_i$ は Betti 多項式を $1+z$ で割った係数で、$\beta_i=c_i+c_{i-1}$。ひとつのランクの最大値、ひとつの Betti 数の最大値、全ランクを同時に比べた極大性は別々の問いになる。極大とは、全成分で劣らず少なくとも一成分で勝つ相手がいないこと。

## 主要結果

1. **方程式数と高次 Betti 数の統一**（定理1.1）。$L\ge3t+2$ とする。$D_i$ を第 $i$ Betti 数のブロックからの最大上積みとおく。$t\to\infty$、$i\sqrt t/h\to0$ のとき、長さと体について一様に

   $$\frac{1}{6\sqrt6}-o(1)\le\frac{D_i}{t^{3/2}\binom{h+1}{i-1}}\le\frac{\sqrt2}{3}+o(1).$$

   $i=1$ で方程式数を回収する。同じ配置がこの範囲の下界を同時に達成する。$i\asymp h/\sqrt t$ では $D_i\asymp t\binom{h+1}i$。中央部の主要項と、後ろから $t+1$ 個のランクの厳密なブロック最大性も示す。最後の $t+1$ 個の Betti 数にも同じ最大性が従う。
2. **定数の最適化と安定性**（命題2.3、定理4.3）。短い区間と、公差 $r,r-1$ の二つの等差数列を使う。本文で定義した構成族の係数は $f(\alpha)=(\alpha-1)/(2(2\alpha)^{3/2})$。唯一の最適比は $\alpha=3$ で、値は $1/(6\sqrt6)\simeq0.06804$。この族で最適値に近づくには比が3に近づく必要がある。全配置での最良定数や共通極限の存在は未解決。上界 $\sqrt2/3\simeq0.47140$ に近づく配置があれば、証明中のグラフは約 $\sqrt{2t}$ 頂点の完全グラフと孤立点の合併に $o(t)$ 回の辺の変更で移る。
3. **重み付き和**（系4.2）。正の固定重み全体を一つの配置で漸近的に扱える。総 Betti 数の最大上積みは $2^{h+1}\big(\min\{t,h/2-t\}+O(\sqrt t)\big)$。これは加法誤差つきの評価であり、主項が小さい境界で相対誤差までは決めていない。
4. **7欠損**（定理5.1、命題5.4）。$L\ge22$ の各ランクと各 Betti 数の最大値は表の最初の3配置で決まる。$L\ge29$ の極大多項式は少なくとも4つ。第3ランクと第 $h-3$ ランクを同時に課すと、D と E が与える同一の極大多項式が必要になる。長い場合の極大多項式をすべて列挙する問題は残る。
5. **標数2の補正**（定理6.1）。6欠損 $H=\{2,5,6,7,8,10\}$、$L\ge20$ の極大多項式 P では、標数0に対する変化は標数2のときに限り $\binom{L-14}4 z^{L-15}(1+z)$。隣接する2項が同じだけ増える。長さ20〜23の増分は順に15、35、70、126。全配置への一般化は主張しない。

| 7欠損の記号 | 欠損集合（反転を同一視） | 役割 |
| --- | --- | --- |
| B | $\{8,9,10,11,12,13,14\}$ | 連続ブロック |
| Q | $\{2,5,6,7,8,L-4,L-3\}$ | $L\ge23$ で方程式数が B より2多い |
| F | $\{2,4,7,8,9,10,11\}$ | $L\ge29$ で $j=h-i=14$ の唯一の勝者 |
| D, E | $\{a,7,8,9,10,11,12\},\ a=2,4$ | $L\ge29$ で同じ極大多項式を実現 |

$L\le14$ では条件を満たす7欠損配置が存在しない。$15\le L\le21$ の完全な達成配置は本文の表1、各ランク値は `ranks.txt` に収録した。極大値に達する20配置の全210ランクは、線形形式で割る前の環で標数2の行列を直接計算して照合した。

| $L$ | 15 | 16 | 17 | 18 | 19 | 20 | 21 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 反転を除いた配置数 | 5 | 63 | 310 | 977 | 2296 | 4733 | 8783 |
| 異なる極大多項式数 | 1 | 1 | 3 | 2 | 2 | 3 | 2 |

## Reproduction

Run from the extracted `NS-P14-R09` directory. The PDF needs only the single TeX file and a suitable TeX installation. The reference environment used pdfTeX 1.40.26, CPython 3.12.14 with the standard library, and GCC 14.2.0 with OpenMP and 128-bit integers. Keep assertions enabled. The longest enumeration can take tens of minutes. The additional direct and uniform checks can be run separately. The number of OpenMP workers is adjustable. Progress goes to standard error.

```sh
set -e
sha256sum -c SHA256SUMS
mkdir -p build
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build NS-P14-R09.tex
done
for name in verify anchors four direct
do
  python3 -B "$name.py" > "build/$name.txt"
  diff -u "$name.txt" "build/$name.txt"
done
for name in pencils ordinary late checks ranks uniform
do
  g++ -O3 -std=c++17 -fopenmp "$name.cpp" -o "build/$name"
  OMP_NUM_THREADS=3 "build/$name" > "build/$name.txt"
  diff -u "$name.txt" "build/$name.txt"
done
```

| Program | What the output certifies or checks |
| --- | --- |
| `verify.py` | Illustrative checks of 3,812,256 selected triples, padding, the small additive basis and the seven-hole binomial comparisons. |
| `pencils.cpp` | Lemma 5.2. Two rank goals on 274,977 capped representatives. |
| `anchors.py` | Lemma 5.3. 542 grouped contraction bounds across 271 representatives. |
| `ordinary.cpp` | Proposition 5.4. Full one-point span on 397,310 representatives at the higher length cutoff. |
| `four.py` | Proposition 5.4. Full symmetric product rank on 4,640 representatives. Uses arithmetic routines from `anchors.py`. |
| `late.cpp` | Proposition 5.4. First three excesses at length 24 on the twelve later and six earliest three-interval models. |
| `ranks.cpp` | Table 1. In each positive characteristic line, the case count is the number of lists with a detected change at that prime. Every comparison includes all lists. The size guard left 1 and 881 blocks with conservative bounds at lengths 20 and 21 respectively. No list relying on these bounds attains a maximal vector. |
| `checks.cpp` | Required rank-11 certificate for F. Also directly checks the initial four ranks of F and Q at lengths 22–24, both unresolved entries from R08 Six for P at lengths 20–23 and the entire characteristic change there. Includes `ranks.cpp` and `pencils.cpp`. |
| `direct.py` | Independent GF(2) calculation in the original homogeneous ring, before taking a linear section. It reproduces all 210 ranks of the 20 short maximal lists, and both entries of P at lengths 20–23. Reads the candidate lists and rank vectors from `ranks.txt`. |
| `uniform.cpp` | Cross-check of Table 1. Uses the same integer reduction as `ranks.cpp` but takes the largest prime correction separately for each component, even if the primes differ. The maximal vectors and all attaining lists agree with the prime-by-prime results. |

The two pencil counts use different length restrictions and may overlap. The short-list count of 17,167 is separate. Earlier papers and the preliminary note are referenced by fixed Git commits in the PDF. The earlier note is also available beside the R09 archive on GitHub.
