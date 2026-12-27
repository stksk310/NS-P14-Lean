# NS-P14 R10 · Cubic relations and the tails of the Betti profile

[English paper](NS-P14-R10.pdf) · [Single-file LaTeX](NS-P14-R10.tex) · [Paper, source and checks](NS-P14-R10.zip) · [R09](https://github.com/stksk310/NS-P14-Lean/tree/477b5c988db4dab00453cc592a4c398f51f8bb21/preprints/R09)

This is a research draft. The proofs extend R08 and R09, and rely on their stated results. The finite range in Theorem 6.1 uses an exact arithmetic certificate. The new results have no Lean certification or independent human review.

## 設定

両端 $0,L$ を残した整数の集合 $I$ で、$I+I=[0,2L]$ を仮定する。$t$ を欠損数、$L$ を公差の歩数とし、$L\ge3t+2$、$h=L-t-1$ とする。数値半群環と接錐の双方について、各配置で最適な Betti 多項式を比較する。基準は $[t+1,2t]$ を欠く連続ブロック。$c_i$ は多項式を $1+z$ で割った第 $i$ 係数で、$\beta_i=c_i+c_{i-1}$。ランク $c_i$ の上積みを $\Delta_i$、ランクと Betti 数それぞれの最大上積みを $M_i,D_i$ と書く。

## 何が証明できたか

| 問い | R10の到達点 | 残る問い |
| --- | --- | --- |
| 最初の逆転位置 | 定理6.1。下表の範囲で、末尾から数えた最初のランク逆転は $j=t+d_t+1$。任意の $t\ge4$ にも両側評価 | $t\ge32$ の等式 |
| 方程式数の定数 | 定理4.1と系4.2。$D_1/t^{3/2}$ は長さを変えても差が一様にゼロに近づく。集積値全体は閉区間 | その区間が一点になるか、値はいくつか |
| グラフ上界 | 定理3.1。極限上限は $\sqrt2/3$ より真に小さい | 最良定数との具体的な差 |
| 高次への移行 | 定理2.1と系2.3。$i\sqrt t/h\to0$ で個々の配置について主項が一致。誤差のべき乗評価も成立 | 最良の誤差指数 |
| 遷移曲線 | 定理4.1、系4.2、系5.3。長さの影響は消え、部分列極限は連続、単調非減少。原点での右微分係数は対応する方程式数の定数 | 部分列によらない一意性、体への依存 |
| 総 Betti 数 | 定理5.2。初めて厳密に改善できる長さは $3t+\Theta(\sqrt t)$ | 先頭係数の極限、一度逆転すれば常に逆転するか |
| 有限個の配置による記述 | 定理7.1。固定した $t$ で、末尾の有界個を除く全ランクを同時に有限個の端の配置で比較できる | 末尾も含めた全極大多項式の分類、特に7欠損 |
| 標数 | 定理7.1。同じ範囲の最大値で、標数0と異なり得る素数は長さによらず有限個 | 末尾全域と個々の全配置に対する主張 |

### 初期と遷移域

$x=i\sqrt t/h\to0$ のとき、最大化する前に次が成り立つ。

$$
\frac{\Delta_i}{\binom h{i-1}}
=\Delta_1+O\!\left(t^{3/2}(x+t^{-1/2})^{1/12}\right).
$$

左辺を $(\Delta_i+\Delta_{i-1})/\binom{h+1}{i-1}$ としても同じ。したがって、方程式数を最大にする一つの配置が初期の各 Betti 数でも漸近最適になる。証明では少数の文字の中に閉じた和の表現をすべて残す。外側で使うグラフの三角形を減らしつつ、内側の三次関係を保つことが要点。

$x>0$ を固定し、$i=\lfloor xh/\sqrt t\rfloor$ とする。$M_i/(t\binom hi)$ と $D_i/(t\binom{h+1}i)$ の部分列極限は同じで、どの極限曲線も次を満たす。

$$
(1-2/x)_+\le F(x)\le 1-\frac{\sqrt2}{x}+\frac{1-e^{-\sqrt2 x}}{x^2}<1.
$$

原点付近では対応する集積値 $b$ に対して $F(x)=bx+O(x^{13/12})$。大きな $x$ では $1-F(x)=\Theta(1/x)$。

### 総 Betti 数と末尾

$L_*(t)$ を $L\ge3t+2$ の中で総 Betti 数がブロックを初めて厳密に超え得る長さとすると、$(L_*(t)-3t)/\sqrt t$ の下極限は少なくとも $2a_{1/2}\simeq2.816136955$、上極限は高々8。下界の正確な定義は定理5.2にある。長さについての単調性は使っていない。

$d_t$ は、0を含む $d+1$ 個の非負整数の二つの和で $[0,t+d]$ を覆える最小の $d$。同じ数を2回使ってよい。$j=h-i$ を小さい方から見て $M_i>0$ となる最初の位置を扱う。

| 欠損数 $t$ | $d_t$ | 最初の $j$ |
| --- | --- | --- |
| 4–5 | 3 | $t+4$ |
| 6–8 | 4 | $t+5$ |
| 9–11 | 5 | $t+6$ |
| 12–14 | 6 | $t+7$ |
| 15–19 | 7 | $t+8$ |
| 20–24 | 8 | $t+9$ |
| 25–31 | 9 | $t+10$ |

十分条件は $L+1-t>t(t+1)$ かつ $h+1>(d_t+1)(t+d_t+1)$。必要最小長を主張していない。任意の $t\ge4$ では $r_t=\min\{r:\binom{r+1}2\ge t\}$ として $t+r_t+1\le j_{\rm first}\le t+d_t+1$。

## Reproduction

The archive includes the English paper, its self-contained source, this guide, two programs, the corresponding transcripts and SHA256SUMS. Run the following from the extracted NS-P14-R10 directory. The build used pdfTeX 1.40.26, GCC 14.2 and CPython 3.12. Keep assertions enabled. Standard Python libraries suffice.

~~~sh
set -e
sha256sum -c SHA256SUMS
mkdir -p build
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build NS-P14-R10.tex
done
g++ -O3 -std=c++17 tails.cpp -o build/tails
build/tails > build/tails.txt
diff -u tails.txt build/tails.txt
python3 -B check.py > build/check.txt
diff -u check.txt build/check.txt
~~~

The mathematical certificate in tails.cpp uses a prefix search, lower bounds from antidiagonals and shifts, and integer minors with greatest common divisor one. Pseudorandom choices with fixed seed select trial minors. Every discarded branch has a deterministic justification. The counts are branch counts, not numbers of different lists or lengths.

The separate check.py computes 1,433 ranks on 199 lists in characteristic two before taking any section. It tests the two endpoint inequalities, normalized monotonicity and three subsets of letters per list. It also checks 528 two-end inequalities, the decreasing-mass estimate on 16,857 examples and the numerical value in Theorem 5.2. These small checks are supplementary. They do not certify the asymptotic arguments.
