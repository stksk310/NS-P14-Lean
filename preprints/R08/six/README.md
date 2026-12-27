# Six omissions and a two-ended formula for syzygies

[English paper](NS-P14-R08-Six.pdf) · [LaTeX source](NS-P14-R08-Six.tex) · [Paper and certificates](NS-P14-R08-Six.zip) · [R08 Five](https://github.com/stksk310/NS-P14-Lean/blob/674a30f3962602fd0801ec06dfbd99c07a1aa69f/preprints/R08/five/NS-P14-R08-Five.pdf) · [R08 Omissions](https://github.com/stksk310/NS-P14-Lean/blob/4218327181f3ff5062bcdaab0e453e71818551fe/preprints/R08/NS-P14-R08-Omissions.pdf)

This research supplement gives a computer-assisted classification for six omissions over arbitrary fields and a symbolic theorem about the first ranks for arbitrary omission counts. The results assume full pair sums throughout. The proofs have no Lean certification or independent human review.

## 6欠損の全長分類

添字の両端 $0,L$ を残し、全ペア和 $2I=[0,2L]$ を仮定する。長さ $L$ は公差の歩数。数値半群環と接錐の両方について、Betti 多項式を $1+z$ で割った係数 $c_i$ を成分ごとに比べる。どの成分でも負けず少なくとも一つで勝つ相手がいないとき、極大と呼ぶ。極大な多項式の達成条件は $m=k_0 L+1$、$k_0\ge2$ で、公差は $m$ と互いに素な正整数。以下、反転を同一視する。

| 長さ | 異なる極大多項式の数 | 達成配置 |
| --- | ---: | --- |
| 12以下 | 0 | 条件を満たす配置なし |
| 13〜17 | 1 | 各長さの全配置は本文の表1に記載 |
| 18 | 2 | {6,7,8,9,10,12} と {2,4,7,10,13,16} |
| 19 | 1 | B と {2,5,8,11,14,17} が同じ最大値 |
| 20 | 2 | B、P |
| 21以上 | 3 | B、P、D＝E |

| 型 | 欠損集合 |
| --- | --- |
| B | {7,8,9,10,11,12} |
| P | {2,5,6,7,8,10} |
| D | {2,6,7,8,9,10} |
| E | {3,6,7,8,9,10} |

長さ20以上では個々のランク、個々の Betti 数の最大化に B と P で足りる。長さ21以上の D＝E は第2ランクで B を上回り、$i=h-3$ で P を上回る。したがって複数ランクを同時に評価するときに必要になる。総 Betti 数は長さ19〜30で B、31以上で P が最大となる。

$h=L-7$、$j=h-i$ とする。命題4.1では P の $j=5,8$ に比較に必要な上下界を与え、両箇所の体ごとの正確な値を求める有限行列を第7節に記載した。極大になる配置の分類は全標数に共通だが、極大な多項式自体は体に依存しうる。たとえば長さ20で P の第5ランクは標数2のときだけ15増える。

## 任意の欠損数に対する統一

- 定理3.1は、中央に残した連続区間の左右で切り詰めた乗法表を使い、全次数の下界と先頭部分での等号を与える。左右の区間数に制限はない。両端がそれぞれ全ペア和を持つ場合、小さい問題の多項式から組み立て直せる。
- 定理3.2は、欠損数 $t$ と先頭のランク数 $r$ を固定したときの同時最大化を扱う。$R=t+r+1$ 以上の連続区間をどれか1つ伸ばすと、補正後の先頭 $r$ ランクは同じ二項係数の漸化式に従う。基準長 $L_*=t+(t+1)R-1$ での辞書順最大化により、十分長い場合の同時最大配置が決まる。$r=1$ では基準長から成り立つ。$r>1$ の基準長と同時最大化が始まる長さは区別する。
- 系3.4は、$t\ge5$、$L\ge3t+2$ のすべてで、最良ブロックに対する方程式数の最大の上積みが正の定数倍の $t^{\log_3 4}$ 以上になることを示す。構成による下界であり、上界との一致は主張しない。

任意の $t$ に関する定理は先頭の固定個数のランクに適用する。長さとともに増える全ランクの極大配置の分類は、この補遺では6欠損を対象とする。

## Reproduction

Extract the ZIP and work in the directory with this README. The reference environment used CPython 3.12.14, python-flint 0.9.0, GCC 14.2.0 with OpenMP and pdfTeX 1.40.26. The C++ programs use the GCC 128-bit integer extension. Keep assertions enabled. Only the simultaneous contraction tests need python-flint. Worker counts can be adjusted. The exact searches take several minutes.

```sh
set -e
sha256sum -c SHA256SUMS
mkdir -p build
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build NS-P14-R08-Six.tex
done
python3 -m pip install --target build/deps python-flint==0.9.0
export PYTHONPATH="$PWD/build/deps"
python3 -B windows_six.py 3 > build/windows_six.txt
python3 -B anchors.py 4 > build/anchors.txt
g++ -O3 -std=c++17 -fopenmp short.cpp -o build/short
OMP_NUM_THREADS=3 build/short > build/short.txt
g++ -O3 -std=c++17 boundary.cpp -o build/boundary
build/boundary > build/boundary.txt
python3 -B verify.py 3 > build/verify.txt
for name in windows_six anchors short boundary verify
do
  diff -u "$name.txt" "build/$name.txt"
done
```

| Program | Role |
| --- | --- |
| `windows_six.py` | Lemma 4.2. Integer minors and small-characteristic extension witnesses. The program tests coprimality, the first span and triple independence after capping gaps. |
| `anchors.py` | Lemma 4.2 and Table 2. Verifies 6,983 lower bounds across 881 representatives. It imports the exact routines from `windows_six.py`. The auxiliary prime only selects a submatrix whose determinant is then evaluated over the integers. |
| `short.cpp` | Table 1. Integral diagonalization of the reduced Koszul matrices for 2,438 reflection classes. At prime 0 the case count is the number of classes. At each positive prime the count records lists with rank changes, and the maximal vectors are recomputed over all classes. |
| `boundary.cpp` | Three integer calculations for P at $j=8$. Uses sparse unit pivots and the diagonalization routine in `short.cpp`. |
| `verify.py` | Additional direct checks over the fields of orders 2, 3 and 23, binomial identities through $h=150$, and the ternary construction through $t=200$. These checks do not replace the proofs. |
