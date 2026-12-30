# NS-P14 · Core II

**Keisuke Sato · Filling an arithmetic progression and the ranks of syzygies**

[Main paper (16 pages)](NS-P14-Core.pdf) · [LaTeX](NS-P14-Core.tex) · [Supplement (4 pages)](NS-P14-Endpoints.pdf) · [LaTeX](NS-P14-Endpoints.tex) · [Verification and scope](VERIFICATION.md)

Research manuscripts. The original interval comparison has a separate [Lean proof](https://github.com/stksk310/NS-P14-Lean/blob/734839a41486803df75a2a3c66455829b19901ca/NSP14/Main.lean). The revised argument and extensions are not certified by that formalization. Both papers give proofs on paper. The supplement takes the endpoint list from [R08, Theorem 1.4(2)](https://github.com/stksk310/NS-P14-Lean/blob/3ca943b61b98064bfaa887c300fecaea9fcfa691/preprints/R08/NS-P14-R08.pdf) as input.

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

| 前稿からの変更 | 読みどころ |
|---|---|
| §4 | 調和和の小さい添字の点検を凸性による積分に替えた。最後の多項式は二次成分の次元の下限で分けると符号が見える。 |
| §5 | 欠損が 2 以上なら常に $R\le Z-2$。ある剰余類が元の上限に届けば、同じ語の長さ 2 と 3 の接頭語が別々の剰余類で 1 ずつ節約する。定数 2 は最良。 |
| §5 | 反復和集合 $nA$ の増分が 3 以上なら、欠損が 3 以上の全域を一つの帰納法で扱う。増分 2 の場合は二文字の単項式に帰着する。長さ 5〜8 の個別計算が消えた。 |
| §6 | 内部で一項欠けたときは §2 の微分を超平面に制限して階数を決める。長さ 4 の特殊値は二行のスペクトル系列の内部次数から得る。主定理自体に例外はない。 |
| 補遺 §4 | 以前は長さ 4〜9 の条件集合を列挙した。今回は最小の矛盾を示す候補を二列で比較し、対ごとの確認で足りる範囲を木の部分木で証明する。全列挙は照合のために残した。 |

[先行する Core 版](https://github.com/stksk310/NS-P14-Lean/tree/836565262b8c4610a989f00aa5956b7eba3026e2/preprints/P14-Core) はそのまま保管してある。§6 の制限の議論は R08 で用いたものを再利用した。新規性・外部査読・受理についての主張はしない。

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
