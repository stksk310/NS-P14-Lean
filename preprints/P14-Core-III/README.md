# NS-P14 · Core III

**Keisuke Sato · Filling an arithmetic progression and the ranks of syzygies**

| English research drafts | PDF | LaTeX |
|---|---|---|
| Main paper, including the proof of Problem 14 and the sharp cost of an interior omission | [16 pages](NS-P14-Core.pdf) | [Source](NS-P14-Core.tex) |
| Simultaneous bounds with both endpoints retained | [4 pages](NS-P14-Endpoints.pdf) | [Source](NS-P14-Endpoints.tex) |
| Reduction to two lists of syzygy gaps with both endpoints retained | [11 pages](NS-P14-Reduction.pdf) | [Source](NS-P14-Reduction.tex) |

[Verification, scope and dependencies](VERIFICATION.md) · [Finite checks](checks/) · [Previous Core II](https://github.com/stksk310/NS-P14-Lean/tree/93bd9df5a08c0d6b98f67e94e3a79664fd285fdb/preprints/P14-Core-II)

The main paper stands alone. The short supplement uses Theorem 1 of the proof appendix. The appendix proves the part of the R08 classification needed for this purpose, using the main paper and standard results, including Macaulay's growth theorem. The original interval comparison has a separate [Lean proof](https://github.com/stksk310/NS-P14-Lean/blob/734839a41486803df75a2a3c66455829b19901ca/NSP14/Main.lean). The new arguments and extensions are not covered by it. These are research drafts without independent human peer review.

## 今回の結論

**本編14ページの系 8.2 が新しい定量評価。** 長さ $v\ge5$、重複度 $m>v+1$ の等差数列から、位置 $2\le a\le v-2$ の一項だけを除く。両端と両端のすぐ隣は残る。局所環でも接錐でも、完成によるランクの増加を $\Delta_i$、Betti 数の増加を $B_i$ とする。同じ有効長で埋め込み次元が増えるすべての完成について、右端の保持を要求せずに取った最小値と比べると、

$$
\begin{aligned}
 \Delta_i &\ge \binom{v-2}{i-1}+v-4 &&(1\le i\le v-2),\\
 B_i &\ge \min\left\{\binom v{i-1},\binom vi\right\}+v-4 &&(1\le i\le v-1).
\end{aligned}
$$

この上乗せ $v-4$ は各長さで全対象次数に共通の定数として最良。公差1で $m=2v+3$ とすれば、上式は $i=v-2$、下式は $i=v-1$ で同時に等号になる。$m=2v+2$ なら最終次数では $\Delta_{v-1}=B_v=1$ まで下がる。総 Betti 数の差には少なくとも $2(v-4)$ の上乗せがある。この総和についての最良性は主張しない。

具体例として $v=6$ で $\langle15,16,18,19,20,21\rangle$ を $[15,21]$ に埋めると、$\Delta_4=6$、$B_5=8$ になる。全体の最小値はそれぞれ 4 と 6 で、どちらにも 2 が加わっている。

## P14 の主張

数値半群の最小生成元の間を埋めたとき、接錐の全 Betti 数は各次数で小さくならない。任意の体で、両側それぞれの最小生成系を使う。本稿は公差が 1 の区間から一般の等差数列へ拡張し、局所環・接錐の比較、等号条件、差の同時最小化まで扱う。

**まず本編の定理 1.1 と式 (1.1) を読めば、結論と強化点が分かる。** 主定理の証明は §7 で完結する。§8 は複数の上限を同時に満たす条件、§9 は環の包含が誘導する写像の限界を扱う。補遺は両端を残す場合の発展で、本編の証明には使わない。

## 何を一つにまとめたか

元の埋め込み次元を $e$、等差数列のステップ数を $L$、重複度を $m$ とする。有効長 $v=\min(L,m-1)$ で、完成先の埋め込み次元は $v+1$。Betti 多項式を $1+z$ で割った係数を $c_i$ とすると、$\beta_i=c_i+c_{i-1}$ となる。平方零代数の基準値を $\theta_i(e)$ と書く。

埋め込み次元が 2 以上増えるとき、全次数で次が成り立つ。

$$
 c_i(X)\le\theta_i(e)+
 \left(\binom v2-\binom e2\right)\binom{e-2}{i-1}\le\theta_i(v)
 \quad(i\ge1,\quad X=R_S,G_S).
$$

§3 では左辺が基準値をどれだけ上回るかを二項係数で割り、その最大値 $\Lambda$ を一つだけ評価する。§4 は重複度元を掛けたときの次数の飛び、§5 は両端の生成元を掛けると同時に消える元を数える。両方に同じ許容量 $\binom v2-\binom e2$ が使える。剰余類を数える部分には二通りの証明がある。

## 証明の読み方

| 場所 | 要点 |
|---|---|
| 本編 §2・§6 | 一つの外積次数の同型から、任意余次元の部分空間に制限しても全射・単射が残る範囲を決める。超平面なら全次数を覆い、失う階数が式 (2.2) で決まる。 |
| 本編 §§3–5 | 生成元にない剰余類を各段階で数え、二通りの剰余計算を式 (3.4) でまとめる。§4 の逆数の重みは残るが、積分・対数は不要になった。 |
| 本編 §7 | 主定理 1.1 の比較と定理 1.3 の最小ベクトルを証明する。本編だけで完結する。 |
| 本編 §8 | 内部欠損の鋭い差、非負の重みによる評価、複数条件の判定を得る。 |
| 付録 §2 | 行と文字を一つずつ戻す。像に非零の単純テンソルがないことから、端の欠損も小行列式と外積で処理できる。R08 で用いた射影空間上の議論を省けた。 |
| 付録 §§3–5 | 2 欠損の小さい場合を明記。3 欠損以上では高次の評価に一つの増分比較を用いる。1 次には和集合の増大と Macaulay の定理を使う。 |

元の R08 にある、等差数列を固定したときの全等号配置の分類までは再録していない。ここで必要な候補による下界とその実現は付録内で証明している。

## 補遺の結論

体、局所環か接錐かの選択、有効長を固定する。両端をともに元の最小生成元として残し、埋め込み次元が増える場合を扱う。表の数字は、複数の上限が同時に実現可能か判定するのに必要十分な部分族の最大サイズ。混合は個別の二種類に総 Betti 数の差を加えたもので、任意の重みは含まない。

| 上限 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10以上 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 個別のランク差 | 1 | 1 | 2 | 3 | 2 | 2 | 3 | 3 | 4 |
| 個別の Betti 数の差 | 1 | 1 | 2 | 3 | 2 | 3 | 3 | 4 | 4 |
| 混合 | 1 | 1 | 2 | 3 | 2 | 3 | 3 | 4 | 4 |

## 検算と実例

Python 3.10 以上の標準ライブラリで検算できる。最初のコマンドは検算のみ、次のコマンドは pdfLaTeX での組版とバイト一致も要求する。TeX 環境の差を許すときはオプションなしで実行する。

~~~sh
python3 -B verify.py --checks-only
python3 -B verify.py --strict
~~~

次の 1 行目は補遺 §3 の 4 条件すべてを課したときの矛盾、2 行目は上限を一つ外したときの実例、3 行目は右端を自由にした場合の実例を返す。記号 x はランク差、y は Betti 数の差、等号の右はそれぞれ上限。

~~~sh
python3 -B witness.py 9 --endpoints y1=9 y3=183 y4=335 y9=6
python3 -B witness.py 9 --endpoints y1=9 y3=183 y4=335
python3 -B witness.py 9 y1=9 y3=183 y4=335 y9=6
~~~
