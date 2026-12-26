# NS-P14　両端を残すときの最小差

**Keisuke Sato, _Sharp gaps with both endpoints retained_**

[English PDF, 10 pages](NS-P14-endpoint-gaps.pdf) · [LaTeX](NS-P14-endpoint-gaps.tex) · [Full archive](https://github.com/stksk310/NS-P14-Lean/blob/preprint/p14-r04-draft/preprints/R04/endpoint-gaps/NS-P14-endpoint-gaps.zip)

[R04 §8](https://github.com/stksk310/NS-P14-Lean/blob/38ecc64bd7be39d58a6df8af792a0e7547b550b9/preprints/R04/NS-P14-R04.pdf) の続編となる研究草稿。前回の[探索メモ](https://github.com/stksk310/NS-P14-Lean/blob/38ecc64bd7be39d58a6df8af792a0e7547b550b9/preprints/R04/follow-up/NS-P14-gap-probe-JA.md)の予想に一般の証明を与え、等号条件を調べた。参照先の R04 本文・Lean 公開版は変更していない。本稿の拡張部分は独立した人間の査読・Lean 検証を経ていない。先行研究を網羅した新規性調査も未実施。

## 二つの最小値が同時に出ない理由

数値半群の最小生成系が $m,m+b,\ldots,m+Lb$ の部分集合で、最初と最後の項をともに含むとする。全項で生成した半群を補完先と呼ぶ。$v=\min(L,m-1)\ge4$ を固定し、元の埋め込み次元が $v$ 以下の例を動かす。補完先の埋め込み次元は $v+1$。ここでは $m,b,L$ 自体は動かしてよい。体は任意に固定し、完備局所環どうし、または接錐どうしを比較する。各環ではそれぞれの最小表示を使う。

第 $i+1$ 微分の像の階数を $c_i$ とする。補完先の値から元の値を引いた差について、$A_i=\min\Delta c_i$、$B_i=\min\Delta\beta_i$ とおく。各半群で $\Delta\beta_j=\Delta c_{j-1}+\Delta c_j$ だが、最小値を別々に取ったときの差は

$$
B_j-A_{j-1}-A_j=\binom{v-2}{j-1} \qquad (3\le j\le v-1).
$$

たとえば $v=6$ では $A_2=10$、$A_3=14$ に対して $B_3=30$。$[11,17]$ から $12$ を除くと階数差は $10,20$ となり、和の最小値 $30$ を実現する。$A_3=14$ を実現するには $m$ の剰余を変える必要がある。第2 Betti数の余分は $16-5-10=1$ なので上の式は延長できない。

## 結果の範囲

- 定理1.1は各次数の最小差を与える。すべて公差1でも達成できる。命題1.2は $m=(p+1)v+1-D$、$1\le D\le v$ として、$D$ が最適値を外れるときの損失を下から評価する。
- 定理5.1は $q=v-2$、$2\le i\le q$ で $A_i$ と $B_{i+1}$ の達成例が一致することを示す。$D=i$ かつ内側の1項だけを除く。$i\le q-2$ なら除く場所は両端のどちらかのすぐ隣に限り、$i=q-1,q$ なら内側のどこでもよい。最終段 $A_{q+1}=B_v=1$ の条件は $D=q+1$ だけでよい。
- さらに $m>v+1$、$L=v$、$\gcd(m,b)=1$ として数値まで固定すると、$2\le D\le i\le q$ で最小階数差は $A_i+(i-D)\binom{q}{i-1}$。端のすぐ隣の1項を除くと、この範囲のすべての次数で同時に最小になる。
- 付録は $A_1=B_1$ と $B_2$ の例外を扱う。有限列挙を使うのはこの付録だけ。二項係数の等式とその等号分類には列挙を使わない。
- 両端を残したまま全次数の Betti 差の総和を最小にする問題は、ここでの次数別の結果だけでは決まらない。

## 再現

ZIP 展開後の `P14-Endpoint-Gaps` 内で実行する。数値計算は Python 3.9 以上の標準ライブラリだけを使う。検査に assert を使うので最適化は無効にする。PDF の再構築にのみ pdfLaTeX と本文冒頭のパッケージが必要。

```sh
sha256sum -c SHA256SUMS
python3 -B rebuild.py
python3 -B first_rows.py
python3 -B checks/independent.py
python3 -B checks/verify.py 4 5 6 7 8 9 10
python3 -B checks/classify.py
```

- `rebuild.py` は一時ディレクトリで TeX を3回処理し、警告・組版エラーと同梱 PDF とのバイト一致を検査する。使用環境は Python 3.12.14 と pdfTeX 1.40.26（TeX Live 2025/dev/Debian）。別バージョンのフォントや TeX ではハッシュが変わりうる。
- `first_rows.py` は付録の整数計算を実行。3項以上の欠損127,694組と2項欠損の小ケース16組を扱う。唯一の別扱い $v=6, Y=\{1,5\}$ は本文で証明する。最後の2行の分布は $v-K$ とその件数。出力例は `first_rows.txt`。
- `checks/independent.py` は最短語長とビット行列の消去で、集合とグラフを用いた上の計算と照合する。全127,710組で次元、関係数、核の上界が一致。両者は同じ数学的上界を用いる。出力は `checks/independent.txt`。
- `checks/verify.py` は R04 定理8.4の候補集合に対し、標数2の接錐で最小値と命題1.2を検査。$4\le v\le10$ の候補493,619件を、公差をまとめられる場合に同じ積の表を共有して118,132回で評価した。具体的には最小オフセット $C$ と同じ剰余の別のオフセット $B$ について $\lambda(B)+(B-C)/m>\lambda(C)$ を長さ $m-1$ まで確認する。根拠は探索メモ末尾を参照。両端の隣の1項を除く構成は有理数体・標数3・5で別途確認した。`checks/results.txt` の末尾2列は $A_1,\ldots,A_{v-1}$ と $B_1,\ldots,B_v$。
- `checks/classify.py` は定理5.1の等号条件を検査。標数2で $4\le v\le8$ の候補をまとめた17,126件と、公差1、$v+2\le m\le3v+1$ の単一欠損964件（$4\le v\le8$ は有理数体と標数3、$v=9,10$ は標数3）。出力は `checks/classify.txt`。
- `checks/direct.py`、`checks/endpoints.py`、`checks/endpoint_min.py` は R04 の検算コードと同一。independent.py、verify.py、classify.pyは照合用であり、一般の証明には使わない。
