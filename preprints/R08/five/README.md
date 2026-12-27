# Five omissions and the first possible final interval

[English paper](NS-P14-R08-Five.pdf) · [LaTeX source](NS-P14-R08-Five.tex) · [R08 Omissions](https://github.com/stksk310/NS-P14-Lean/blob/4218327181f3ff5062bcdaab0e453e71818551fe/preprints/R08/NS-P14-R08-Omissions.pdf) · [R08 Pair](https://github.com/stksk310/NS-P14-Lean/blob/40120fc7d8031a4241ff4bdf9835adcb1bf1f59f/preprints/R08/pair/NS-P14-R08-Pair.pdf)

This supplement accompanies the R08 draft. It contains two results with different scopes. The first uses a finite, characteristic-independent certificate. The second is a symbolic comparison within a specified class. The source and its two companion references use the same rank order. All citations in the PDF point to fixed revisions.

## 1　5欠損の極大多項式の分類

添字は $[0,L]$ で、$L$ は公差の歩数。両端を残し、全ペア和 $2I=[0,2L]$ を仮定する。数値半群環と接錐のどちらにも適用する。全 Betti 多項式を $1+z$ で割った係数 $c_i$ を成分ごとに比較する。下表の配置は反転を同一視したもの。

| 長さ | 極大多項式の数 | 達成する欠損集合 |
| --- | --- | --- |
| 11以下 | 0 | 条件を満たすリストなし |
| 12 | 1 | {2,4,6,8,10} |
| 13 | 1 | P または {2,5,6,8,11} |
| 14 | 1 | P、{2,5,6,9,12}、{3,4,8,9,10} |
| 15 | 2 | P と {5,6,7,8,10} |
| 16 | 1 | B または {2,5,8,11,14} |
| 17以上 | 2 | B と P |

ここで B はブロック型 {6,7,8,9,10}、P は {2,5,6,7,8}。多項式の達成条件は $m=k_0 L+1$、$k_0\ge2$、公差は $m$ と互いに素な正整数。長さ17以上では P が方程式の個数で2勝ち、B が高次で勝つ。総和は長さ16〜24で B、25以上で P が勝つ。長さ24で P が43,210小さく、25で122,780大きい。

長さ14と15では個々のランクに標数依存がある。長さ14の {3,5,6,9,11} は標数2で $c_3$ が505から507に、長さ15の {2,4,9,10,12} は標数3で $c_4$ が1355から1356に変わる。極大多項式とその達成配置は全標数で共通。

## 2　3区間での統一式

欠損数 $t\ge4$ について、残した項が3つの極大連続区間をなし、最後の区間が可能な限り早く始まる配置を比較した。長さの条件と達成配置は論文の表2を参照。最初の2区間を $[0,u],[p,p+v]$ とし、$n=u+v$、$s=2n+1-t$ と置く。$s$ は最初の2区間から出るペア和で、重複または最終区間の開始点以降に入る余分な項の数。

| $t$ を4で割った余り | $s$ | 最初にブロックを上回るランク | その差 | 最初に上回る長さ |
| --- | --- | --- | --- | --- |
| 0 | 1 | 2 | $\binom n2$ | $3t+3$ |
| 1 | 0 | 1 | $n$ | $3t+2$ |
| 2 | 1 | 2 | $\binom n2$ | $3t+3$ |
| 3 | 2 | 3 | $\binom n3$ | $3t+4$ |

$h=L-t-1$ 個のうち $n$ 個に印を付ける。サイズ $i$ の部分集合ごとに、印の数が $s$ を超えた分だけ足す。この合計を $G_i$ とすると、最良ブロックのランクからの上積みは $\max(0,G_i-\max(0,2t-h+i)\binom hi)$。正の上積みがあるランクは連続する。ブロックとの比較は $L\ge3t+1$。

4・5欠損では全ペア和を満たす全配置の最大ランクにこの式を使える。6欠損以上での全配置の分類は未解決。例えば7欠損のこのクラスでは長さ25から第3ランクで初めて4上回る一方、R08第7節の両端を使う別構成は長さ23から第1ランクで上回る。

## Reproduction

The ZIP contains the complete LaTeX source, the PDF, five Python programs, their transcripts, this guide and a SHA-256 manifest. Extract it and use the directory containing this README. The tests use the standard library and require assertions. They were run with CPython 3.12.14. The PDF was built with pdfTeX 1.40.26. The first and fourth tests can take several minutes. The worker count can be changed without changing the deterministic certificate search.

```sh
set -e
sha256sum -c SHA256SUMS
mkdir -p build
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build NS-P14-R08-Five.tex
done
for test in windows_five short_five verify_five runs subsets
do
  python3 -B "$test.py" > "build/$test.txt"
  diff -u "$test.txt" "build/$test.txt"
done
```

| Program | Scope |
| --- | --- |
| `windows_five.py` | Proof of Lemma 3.1. Exact minor and gcd checks, with finite extension witnesses for small characteristics. Uses 5,262 pencil tests, 5,262 triple tests, 42,096 ten-product tests, 42 nine-product tests and 36 two-point tests at each of four sizes. Seeds are fixed by test group and shard. |
| `short_five.py` | Short-length part of Theorem 1.1. Integer unit pivots followed by unimodular diagonalization. Reports all sensitive lists, all maximal vectors and their equality cases. Output labelled char 0 applies outside the primes listed at that length. |
| `verify_five.py` | Checks the rank, Betti and sum formulas for $10\le h\le200$. Recomputes 1,062 ranks directly over three prime fields, using list parameters from the short transcript and seven further examples. |
| `runs.py` | Enumerates the three-interval placements up to the proposed earliest starts for $4\le t\le51$. Tests the first ranks by finite differences and uses direct Koszul matrices at selected lengths for $4\le t\le11$. The last line tests seven indices. The field and indices are recorded on each line. |
| `subsets.py` | Compares the subset formula with the winning strand at every rank of 2,560 parameter pairs. Also enumerates every subset at the first strict length for each of $t=4,5,6,7$. |

Only the first two programs are used as parts of the five-omission proof. The remaining three are finite cross-checks. The proofs rely on the cited R08 results. This is an AI-assisted research draft awaiting independent mathematical review. The supplement has no Lean certification. The previous drafts and the Lean sources are unchanged.
