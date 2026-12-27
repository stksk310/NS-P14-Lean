# NS-P14 R11 · Extremal syzygies and additive bases for incomplete progressions

[English paper](NS-P14-R11.pdf) · [Single-file LaTeX](NS-P14-R11.tex) · [Complete archive](NS-P14-R11.zip) · [R10](https://github.com/stksk310/NS-P14-Lean/tree/d1adf818420204dba662df57de08d0c0ffaa5785/preprints/R10)

Research draft. The paper uses the stated results of R08–R10. The new work has no Lean certification or independent human review. The proofs of the limit statements use no numerical enumeration.

## 今回の結論

| 問い | R11で得られた結果 | 残る問題 |
| --- | --- | --- |
| 任意欠損数の末尾 | 定理2.1で全欠損数の主項、定理2.4で欠損数と長さを同時に増やせる誤差評価、系2.5で逆転後の第2項 | 主項が0のときに小さな逆転が先に起こるか |
| 最初の厳密な逆転 | 定理9.1で4〜43欠損を確定。全標数に対応 | 44欠損以上の一般式。二つの端に分けると必要な位置の数が減る場合があるか |
| 3/2乗則 | 定理3.1で下界を約0.06804から約0.09610へ改善。定理7.4で上界の差を明示 | 全配置での最良定数、極限の存在 |
| 遷移曲線 | 定理4.2で無限遠の係数を同定。定理6.1で曲線の一意性を片側の収束と同値にした。集積曲線の集合は固定した体ごとに連結 | 部分列によらない収束、曲線内部の標数依存性 |
| 高次Betti数 | 定理5.2で初期領域の誤差指数を1/12から1/3に改善。命題6.3で長さ変更による差を評価 | 最適な誤差指数 |
| 総Betti数 | 式(8.3)で逆転長の正規化上界を8から約7.48331へ改善 | 極限定数と一度逆転した後の単調性 |
| 極大多項式と標数 | 系9.2で4〜43欠損の全順位の個別最大値について、例外になり得る素数は有限個。命題9.3で末尾に共通の損失を決定。系9.4で有限個の配置による同時近似 | 7欠損を含む全極大多項式の厳密な分類、一般の欠損数での例外素数の制御 |

## 読むための記号

両端を残す整数集合 $I\subset[0,L]$ について $I+I=[0,2L]$ を仮定する。欠損を $t$ 個とし、$L\ge3t+2$、$h=L-t-1$ とする。各配置で最適なBetti多項式を $1+z$ で割った第 $i$ 係数をランク $c_i$ と呼ぶ。基準は $[t+1,2t]$ を欠く連続ブロック。これを超えるランクの上積みを $\Delta_i$ とし、$M_i=\max_I\Delta_i$、$D_i=\max_I(\Delta_i+\Delta_{i-1})$ と置く。後者がBetti数そのものの最大上積みである。

### 末尾を決める二つの和

$d_e$ は、0を含む $d+1$ 個の非負整数を選び、その二つの和で $[0,e+d]$ の全整数を覆える最小の $d$。同じ数を2回使ってよい。$d_t^*=\min_{a+b=t}(d_a+d_b)$ とすると、任意の固定した $t,j$ で、$L$ を大きくしたとき

$$
\frac{M_{h-j}}{\binom hj}
=(\min(j,2t)-t-d_t^*)_++O_{t,j}(h^{-1}).
$$

$D_{h-j}/\binom{h+1}{j+1}$ では右辺の $j$ を $j+1$ に替える。定理2.4の長さ条件では、十分大きい $t$ に対し $0\le j\le 2t$ の全域で、ランク側の正規化値を四捨五入すれば上の整数主項に一致する。

実際に $M_{h-j}>0$ となる最初の $j$ を $J_t(L)$ とする。下表の十分条件は $L+1-t>t(t+1)$ かつ $h+1>(d_t+1)(t+d_t+1)$。必要最小長は主張していない。

| $t$ | $d_t=d_t^*$ | $J_t(L)$ |
| --- | --- | --- |
| 4–5 | 3 | $t+4$ |
| 6–8 | 4 | $t+5$ |
| 9–11 | 5 | $t+6$ |
| 12–14 | 6 | $t+7$ |
| 15–19 | 7 | $t+8$ |
| 20–24 | 8 | $t+9$ |
| 25–31 | 9 | $t+10$ |
| 32–36 | 10 | $t+11$ |
| 37–43 | 11 | $t+12$ |

一般には $r_t=\min\{r:\binom{r+1}2\ge t\}$ として $t+r_t+1\le J_t(L)\le t+d_t^*+1$。主項がゼロでも有限長で正の値を取る可能性がある。第9節冒頭には、活性位置の数が8でも一般点での乗法ランクが7になる10欠損の例を収録した。

### 原点と無限遠のつながり

$x=i\sqrt t/h$ のスケールで $M_i/(t\binom hi)$ の極限曲線を $F$ とする。任意の同時集積値 $b=\lim D_1/t^{3/2}$ に対し

$$
\frac{47}{6}\left(\frac5{94}\right)^{3/2}
\le b=F'(0+)\le\frac{\sqrt2}3-2\cdot10^{-8},
\qquad F(x)=bx+O(x^{4/3})\quad(x\downarrow0).
$$

左辺は定理3.1の構成族で $k=3,\ \alpha=21/5$ のときに得られる。その族の範囲は $k$ 固定、$\alpha\ge1$ が有界な場合である。任意の位置の配置を許した最適性は未確定。

$A(F)=\lim_{x\to\infty}x(1-F(x))$ が必ず存在し、

$$
6\sqrt{2/35}\ \le A(F)\le
\liminf_t\frac{J_t(L)-t-1}{\sqrt t}
\le\limsup_t\frac{d_t^*}{\sqrt t}\le\sqrt{7/2}.
$$

ここで極限は同じ欠損数の部分列上で取り、長さは各欠損数の十分条件を満たすよう選ぶ。両端で欠損した和の全表現に使われる位置を数えると、全部を扱う最小コストは $d_t^*$ になる。無視してよい和の割合を極限でゼロにすると、正規化したコストは $A(F)$ になる。二つの極限操作が交換できるかは未解決。

## Reproduction

Use the extracted NS-P14-R11 directory. The build used pdfTeX 1.40.26, GCC 14.2 and CPython 3.12. Keep assertions enabled. The C++ program uses the GNU 128-bit integer extension. The Python checks use only the standard library.

~~~sh
set -e
sha256sum -c SHA256SUMS
mkdir -p build
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build NS-P14-R11.tex
done
g++ -O3 -std=c++17 endpoints.cpp -o build/endpoints
build/endpoints > build/endpoints.txt
diff -u endpoints.txt build/endpoints.txt
python3 -B check.py > build/check.txt
diff -u check.txt build/check.txt
~~~

The certificate in endpoints.cpp enumerates the basis ranges and checks the one-point rank inequality at every jump through 37, which covers all budgets through 43. It uses monotone prefix bounds, shifts, and integer minors of collective gcd one. Seeded trial inputs only find witnesses. Every pruned branch has a deterministic justification in Section 9.1. The transcript counts branches. The [earlier search](https://github.com/stksk310/NS-P14-Lean/tree/1c7d12dfc4bb81c2a1916bbfeac92162cc47fee2/preprints/R11) checks the last three jumps with fewer pruning rules and a different elimination order.

The supplementary check.py tests all covered prefixes ending in a hole through position 17, exterior monotonicity over GF(2), 71 ranks in seven original homogeneous presentations, the rigid-triple tests, the stated bases and numerical inequalities. These finite checks do not establish the general theorems.

