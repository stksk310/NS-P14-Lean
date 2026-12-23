# 7 生成元が5個以上の場合（狭い幅）

この章では \(q\ge3\)（\(e=q+2\ge5\)）とし、第4章の記号を使う。次を示す。

> **命題 7.1.** \(e\ge5\)、\(w\le m-2\) なら、\(1\le i\le e\) について \(\beta_i(G_S)\le\beta_i(G_{\widetilde S})\)。

\(1,\ldots,u-1\) のうち内部の差として使われていない整数の個数を \(t=u-1-q\) とおき、\(t\) の大きさで分ける。

| 欠けている個数 | 幅 | 状況 | 扱う節 |
|------------------|------------------------|--------------------------------------------|--------------------|
| \(t=0\) | \(u=e-1\) | 算術列 | 補題 5.1 |
| \(t=1\) | \(u=e\) | 一つだけ欠ける。\(Q_C\) がほぼ完全に分かる | 7.1 |
| \(2\le t\le q\) | \(e+1\le u\le2e-3\) | 密。どの剰余にも2歩以内で届く | 7.2（\(e\ge6\)） |
| \(t\ge q+1\) | \(u\ge2e-2\) | 疎。Kneser で距離を抑える | 7.3（\(e\ge6\)） |
| \(e=5\)、\(u\ge6\) | | 上の二つでは余裕が足りない | 7.4 |

以下、範囲内の \(i\) について \(\beta_i(G)\le F_i^{\min}(u)\) を示す（補題 2.3）。

## 7.1 一つだけ欠ける場合 \(u=q+2\)

**補題 7.2.** \(u=q+2\) なら \(\beta_i(G)\le F_i^{\min}(u)\)（\(1\le i\le u\)）。

*着想。* ほとんどの和が端点変数を含む形に書き直せるので、\(Q_C\) の次数2以上には高々2次元しか残らない。
しかもその積は、変数どうしを一対一に組み合わせる「完全な対」になる。そのため Koszul 境界の階数を下から正確に評価できる。

**証明.** 欠けている差を \(h\)、\(\mathcal B=\{0,\ldots,u\}\setminus\{h\}\) とする。
\(n\) 個の和の全体を \(n\mathcal B\) と書けば、\(Q_C\) の次数 \(n\) の基底は \(n\mathcal B\) から \((n-1)\mathcal B\) と \((n-1)\mathcal B+u\) を除いたものである。

*内部が欠ける場合（\(2\le h\le u-2\)）。* \(h=1+(h-1)\)、\(h+u=(u-1)+(h+1)\) なので \(2\mathcal B=[0,2u]\)。
よって次数2の基底は \(z_-=(2,h)\) と \(z_+=(2,h+u)\) の二つで、\(2\mathcal B\cup(2\mathcal B+u)=[0,3u]\) から次数3以上は消える。
したがって \(P=q+3\) である。どの基底も \(L\le1\) なので \(R=0\)。

内部の差を \(h\) より小さい \(U\)（\(r=h-1\) 個）と大きい \(Z\)（\(s=u-h-1\) 個）に分ける。\(r+s=q\)、\(r,s\ge1\)。
次数2で消えない積は、\(U\) の中で和が \(h\) になる組（値 \(z_-\)）と、\(Z\) の中で和が \(h+u\) になる組（値 \(z_+\)）だけであり、
どちらも、各元にちょうど一つの相手 \(a^*\) が決まる。

Koszul 境界のうち次数1から2への部分 \(D_i:Q_1\otimes\bigwedge^i\to Q_2\otimes\bigwedge^{i-1}\) を見る。
行 \(z_-\otimes e_J\) は、\(U\not\subseteq J\) なら、\(a\in U\setminus J\) を選んで得られる列 \(a^*\otimes e_{J\cup\{a\}}\) に成分 \(\pm1\) を持つ。
この列の成分はこの行にしかない。\(z_+\) についても同じである。異なる行には異なる列が対応するので
\[
\operatorname{rank}D_i\ge2\binom q{i-1}-\binom s{i-1-r}-\binom r{i-1-s}.
\]
次数0から1への部分の階数は \(\binom qi\) 以上である（補題 2.5 の証明）。
\(b_i=(q+3)\binom qi-\operatorname{rank}\partial_i-\operatorname{rank}\partial_{i+1}\) に代入して整理すると
\[
b_i(Q_C)\le i\binom{q+1}{i+1}-2\binom q{i-1}+T_i,\qquad T_i=\binom{s+1}{i-r}+\binom{r+1}{i-s}.\tag{7.1}
\]
(4.8) に \(P=q+3\)、\(R=0\) を入れ、\((q+1)\binom q{i-1}=i\binom{q+1}i\) を使えば
\[
\beta_i(G)\le i\binom{q+2}{i+1}+T_i.
\]
あとは \(T_i\le\min\{\binom{q+2}{i-1},\binom{q+2}i\}\) を示せばよい。
\(q+1\) 元集合から \(s+1\) 元を除いた \(r\) 元のうち、\(r-c\) 元を必ず選ぶことにすると
\[
\binom{s+1}{i-r}\le\binom{q+1}{i-c}\qquad(0\le c\le r)\tag{7.2}
\]
が分かり、\(r,s\) を入れ替えても同じである。
\(c=0\) と \(c=1\) を二つの項に使えば \(T_i\le\binom{q+1}i+\binom{q+1}{i-1}=\binom{q+2}i\)。
\(q\ge3\) なので \(r,s\) の一方は2以上であり、その項に \(c=2\)、他方に \(c=1\) を使えば \(T_i\le\binom{q+2}{i-1}\)。

*端が欠ける場合（\(h=1\) または \(h=u-1\)）。* \(h=1\) なら \(2\mathcal B=\{0\}\cup[2,2u]\) で、次数2の基底は \((2,u+1)\) だけ、次数3以上は消える。
\(h=u-1\) も、\((n,B)\mapsto(n,nu-B)\) で基底を数えれば同じで、次数2の基底は \((2,u-1)\) だけである。
したがって \(P=q+2\)、\(R=0\) で、\(q\) 個の変数全体が一つの完全な対をなす。
同じ計算で \(\operatorname{rank}D_i\ge\binom q{i-1}\)（\(i\le q\)）となり、\(i=q+1\) でだけ1不足するので
\[
\beta_i(G)\le i\binom{q+2}{i+1}+\mathbf 1_{i=q}+\mathbf 1_{i=q+1}.\tag{7.3}
\]
\(i=q,q+1\) では \(\binom{q+2}{i-1}\) と \(\binom{q+2}i\) がともに1以上なので足りる。□

## 7.2 密な場合

**補題 7.3.** \(q\ge3\)、\(0\le t\le q\) なら
\[
P\le W=q+1+2t,\qquad R\le t,\qquad t\le2\ \Rightarrow\ R=0.\tag{7.4}
\]

**証明.** \(A=\{0,a_1,\ldots,a_q\}\) は \(q+1>u/2\) 個の剰余からなるので、どの \(r\) についても \(A\) と \(r-A\) は交わり、\(r\) に2歩以内で届く。
1歩の剰余が \(q\) 個、2歩の剰余が \(t\) 個だから \(W=1+q+2t\)、\(W-u=t\) である。

残る内部語の長さを \(n\) とする。その中の長さ \(l\ge2\) の部分語の和が、\(0\) または内部の差 \(a_j\) と \(\bmod u\) で等しければ、
その部分は端点変数を含む形に書き直せるので、残らない。よって長さ \(2,\ldots,n\) の始めの部分の和は、すべて欠けている剰余である。
しかも互いに異なる（二つが等しければ、その間の部分語の和が0になる）。ゆえに \(n-1\le t\) で、
空でない語の第一座標は \(n-1\) 以下だから \(H_x\le t\)。命題 4.5 から (7.4) を得る。□

**補題 7.4.** \(q\ge4\)、\(2\le t\le q\) なら、すべての \(i\ge1\) で \(\beta_i(G)\le i\binom u{i+1}\)。

*着想。* \(Q_C\) の形は分からないが、同じ Hilbert 関数を持つものの中でBetti数が最大なのは lex 商である。
lex 商では、次数2以上の部分は後ろの少数の変数だけに集まるので、Betti数の超過分 \(\mathcal K\) が小さいことが分かる。

**証明.** *lex 商。* \(h_n=\dim(Q_C)_n\) とし、同じ Hilbert 関数を持つ lex イデアル \(\mathfrak l\) による商を \(\mathsf Y/\mathfrak l\) とする
（\(y_1>\cdots>y_q\)）。\(S_j(n)\) を、最初の \(j\) 個の変数だけで書ける次数 \(n\) の標準単項式の個数とする。
\(\mathfrak l\) では、因子の変数を番号の小さいものに替えてもイデアルに残る。
したがって、最大変数が \(y_j\) の次数 \(n\) の単項式が極小生成元でないことは、\(y_j\) を一つ除いてもイデアルに残ることと同じである。個数を数えると、極小生成元は
\[
S_j(n-1)-S_j(n)+S_{j-1}(n)
\]
個ある。\(S_j(1)=j\) に注意して \(n\ge2\) について足すと \(j+\sum_{n\ge2}S_{j-1}(n)\) 個である。[BHP, EK] により
\[
b_i(Q_C)\le i\binom{q+1}{i+1}+\mathcal K\binom{q-1}{i-1},\qquad\mathcal K=\sum_{n\ge2}\sum_{j=1}^qS_{j-1}(n).\tag{7.5}
\]
第一項には \(\sum_jj\binom{j-1}{i-1}=i\binom{q+1}{i+1}\) を使った。

*\(\mathcal K\) の上界。* \(2\le r\le q\)、\(\binom{r+1}2\ge2t\) となる \(r\) を取る。
\(\sum_{n\ge2}h_n=P-1-q\le2t\) であり、最後の \(r\) 個の変数の次数 \(n\ge2\) の単項式は \(\binom{r+1}2\) 個以上あるので、次数2以上の標準単項式はすべてこの \(r\) 変数で書ける。
そこで \(\mathfrak l\) をこの \(r\) 変数に制限した lex 商 \(A'\) を考える。\(h'_1=r\)、\(h'_n=h_n\)（\(n\ge2\)）であり、\(\mathcal K\) は変わらない。
\(A'\) の関係の個数は (7.5) と同じ数え方で \(b_1(A')=\binom{r+1}2+\mathcal K\)。一方、(2.9) は
\(b_1(A')\le r+\frac{r(r-1)}2+(r-1)\sum_{n\ge2}\frac{h_n}{n+1}\) を与える。よって
\[
\mathcal K\le(r-1)\sum_{n\ge2}\frac{h_n}{n+1}\le\frac{2t(r-1)}3.\tag{7.6}
\]

*支払い。* \(\mathsf a_i=\binom{q-1}{i-1}\)、\(\mathsf c_i=\binom q{i-1}\)、\(\mathsf b_i=\binom{q+1}{i-1}\) とおくと \(\mathsf a_i\le\mathsf c_i\le\mathsf b_i\)。
\(\binom{q+1+t}{i+1}\) を Vandermonde の等式で展開し、最初の三項を残すと
\[
i\binom u{i+1}-i\binom{q+1}{i+1}\ge t(q+1)\mathsf c_i+i\binom t2\mathsf b_i.\tag{7.7}
\]
(4.8)、(7.4)、(7.5) から、示すべきことは、この右辺が \((q+1+2t)\mathsf c_i+R\,\mathsf b_i+\mathcal K\mathsf a_i\) 以上であることである。

\(t=2\)：\(r=3\) とすると \(\mathcal K\le8/3\) から \(\mathcal K\le2\)、また \(R=0\)。差は \((q-3)\mathsf c_i+i\mathsf b_i-2\mathsf a_i\ge0\)。

\(3\le t\le q\)：\(r=t\) とする（\(\binom{t+1}2\ge2t\)）。\(\mathcal K\le\frac{2t(t-1)}3\)、\(R\le t\)、\(i\binom t2-t\ge\frac{t(t-3)}2\ge0\) から、差は \(\gamma\,\mathsf c_i\) 以上で
\[
6\gamma=12(q-4)+5(t-3)^2+(t-3)+6(t-3)(q-t)\ge0.\qquad\square\tag{7.8}
\]

## 7.3 高次行の補題と、疎な場合

(4.9) の右辺は \(P\) と \(R\) の一次式である。次の補題により、第2行さえ払えれば、それより上の行は自動的に払える。

**補題 7.5.** \(e\ge2\)、\(u\ge e\) とし、有理数 \(\mathcal B\) に対して
\[
U_i=\mathcal B\binom ei-u\binom{e-1}{i-1}-\binom{e-1}{i+1}
\]
とおく。\(U_2\le2\binom u3\) なら、すべての \(2\le i\le e\) で \(U_i\le i\binom u{i+1}\)。
特に、狭い幅の \(S\) で \(P\le\mathcal B\)、\(R\le\mathcal B-u\)、\(U_2\le2\binom u3\) なら、\(2\le i\le e\) で \(\beta_i(G)\le i\binom u{i+1}\)。

**証明.** \(U_i\le i\binom u{i+1}\) は \(\mathcal B\le\mathcal T_i(u)\)、
\[
\mathcal T_i(u)=\Bigl[i\binom u{i+1}+u\binom{e-1}{i-1}+\binom{e-1}{i+1}\Bigr]\Big/\binom ei
\]
と同値である。\(\mathcal T_i\) は \(i\) について非減少であることを示す。Pascal の等式から
\[
\mathcal T_i(e)=e-1+\frac ie,\qquad\mathcal T_i(u+1)-\mathcal T_i(u)=i\,\frac{\binom ui}{\binom ei}+\frac ie.
\]
\(u\ge e\) では \(\binom ui/\binom ei\) は \(i\) について非減少（隣との比は \(\frac{u-i}{e-i}\ge1\)）だから、出発点も増分も \(i\) について非減少である。
よって \(\mathcal T_i(u)\ge\mathcal T_2(u)\ge\mathcal B\)。
後半は、(4.9) に二つの上界を代入し、Pascal の等式で整理すると \(\beta_i(G)\le U_i\) になることによる。□

**補題 7.6.** \(e\ge5\)、\(u\ge e-1\) とし、\(s=\lfloor e/2\rfloor\)、\(\Delta=u-e+1=sk+b\)（\(0\le b<s\)）とおく。
\[
\begin{gathered}
P\le\mathcal B,\qquad R\le\mathcal B-u,\\
\mathcal B:=u+\sum_{j\ge0}(\Delta-sj)_+=u+\frac{\Delta^2}{2s}+\frac\Delta2+\frac{b(s-b)}{2s}\le\frac{u^2}{e-1}.
\end{gathered}\tag{7.9}
\]

**証明.** \(A=\{0,a_1,\ldots,a_q\}\) は \(\mathbb Z/u\) を生成する \(e-1\) 元集合である。
\((n+1)A\) が全体でないとき、その安定化群を \(H\)、\(A+H\) の剰余類の個数を \(c\) とすると \(c\ge2\)、\(c\lvert H\rvert\ge e-1\) で、
Kneser の定理から \(n\) を1増やすごとに \((c-1)\lvert H\rvert\ge\frac{e-1}2\)、したがって \(s\) 個以上増える。
\(W=u+\sum_{n\ge1}(u-\lvert nA\rvert)\) に代入して \(W\le\mathcal B\) を得る。命題 4.5 から最初の二式が出る。
等差数列の和が中央の等式であり、最後の不等式は
\[
2\bigl(u^2-(e-1)\mathcal B\bigr)=s(2s-e+1)k^2+(e-1)sk+2(2s-e+1)kb+2b^2\ge0
\]
（\(2s\ge e-1\)）による。□

**補題 7.7.** \(e\ge6\)、\(u\ge2e-2\) なら、\(1\le i\le e\) で \(\beta_i(G)\le F_i^{\min}(u)\)。

**証明.** *第1行。* \(\beta_1\le b_1(Q_C)+P+R\) に (2.10) の二式を代入する。第二式では \(h_2\le\binom{q+1}2\) を使う。
\[
\beta_1\le\frac{e+3}3\mathcal B-u+\frac{e(e-1)}6,\qquad\beta_1\le\frac{e+5}4\mathcal B-u+\frac{(e-1)e(e+1)}{24}.\tag{7.10}
\]
\(z=u-(2e-2)\ge0\) とおく。\(e\ge10\) では第一式と \(\mathcal B\le u^2/(e-1)\) から
\[
\binom u2+1-(\text{上界})=\frac{(e-1)(e-10)}2+1+\frac{4e-33}6z+\frac{e-9}{6(e-1)}z^2>0.
\]
\(6\le e\le9\) では第二式と、(7.9) で \(b(s-b)\le\lfloor s^2/4\rfloor\) とした上界 \(\mathcal B_*\) を使う。

| \(e\) | \(\mathcal B_*\) | \(\binom u2+1-(\text{上界})\) |
|---:|---|---|
| 6 | \((u^2-u+12)/6\) | \(z^2/24+43z/24+1/2\) |
| 7 | \((u^2-3u+20)/6\) | \(2z+1\) |
| 8 | \((u^2-2u+25)/8\) | \(3z^2/32+63z/16+211/32\) |
| 9 | \((u^2-4u+36)/8\) | \(z^2/16+17z/4+29/4\) |

*第2行以上。* 補題 7.5 により \(i=2\) だけでよい。\(\mathcal B\le u^2/(e-1)\) から
\[
2\binom u3-U_2\ge\frac u6\bigl\{2u^2-(3e+6)u+6e-2\bigr\}+\binom{e-1}3.
\]
\(e=7+y\)（\(y\ge0\)）、\(u=2e-2+z\) なら中括弧は \(2y^2+5yz+12y+2z^2+21z+4>0\)。
\(e=6\)、\(u\ge10\) なら右辺全体が \(\frac{(u-10)(u-3)(u+1)}3\ge0\)。□

## 7.4 生成元が5個の場合

> この節は差し替えの単位である。結論は「\(q=3\)、\(u\ge6\) の全行」である。

\(q=3\) とする。\(u=4,5\) は補題 5.1 と 7.2 で済んでいる。

**\(u=6,7\)。** (7.4) から、\(u=6\) では \(P\le8\)、\(R=0\)。\(u=7\) では \(P\le10\)、\(R\le3\)、\(H_x\le3\)。

第1行。(2.10) の第一式は \(b_1\le\frac23P+\frac{10}3\) である。
\(u=6\) では \(b_1\le8\)、\(\beta_1\le16=\binom62+1\)。
\(u=7\) で \(R=0\) なら \(b_1\le10\)、\(\beta_1\le20\)。
\(u=7\) で \(R>0\) なら、\(H_x\ge3\) が必要なので、長さ4以上の語が残り、\(\sum_{n\ge3}h_n\ge1\) である。
(2.9) で次数3以上の重みを \(1/4\) で抑えると \(b_1\le10-\frac16\)、整数なので \(b_1\le9\)。よって \(\beta_1\le9+10+3=22=\binom72+1\)。

第2–5行。(4.9) に代入すると次の通りで、すべて収まる。

| \(u\) | 上界（\(i=2,3,4,5\)） | \(F_i^{\min}(u)\) |
|---:|---|---|
| 6 | 44, 31, 8, 0 | 46, 60, 39, 11 |
| 7 | 68, 57, 22, 3 | 77, 126, 119, 56 |

**\(u\ge8\) の第2–5行。** 補題 7.5 と 7.6 を使う。
\(u=8\) では \(\mathcal B=8+4+2=14\)、\(U_2=10\cdot14-36=104\le112=2\binom83\)。
\(u\ge9\) では \(\mathcal B=u^2/4\) と取り、\(z=u-9\) として
\[
2\binom u3-\Bigl(\frac52u^2-4u-4\Bigr)=\frac{2z^3+33z^2+136z+33}6>0.
\]

**\(u\ge8\) の第1行。** 補題 7.6 の Kneser の増分は2以上だが、ほとんどの場合は3以上ある。
増分が2になるのは、\((c-1)\lvert H\rvert\le2\)、\(c\lvert H\rvert\ge4\)、\(c\ge2\) を満たす場合、つまり \(\lvert H\rvert=c=2\) だけである。
このとき \(A\) は位数2の部分群 \(\{0,u/2\}\) の二つの剰余類からなり、
\[
u=2h,\qquad\{a_1,a_2,a_3\}=\{\tau,\,h,\,\tau+h\}\quad(0<\tau<h)\tag{7.11}
\]
となる。これを**対蹠型**と呼ぶ。

*対蹠型でない場合。* 増分が3以上なので \(W\le u+\sum_{j\ge0}(u-4-3j)_+\le\frac{u^2+u+6}6\)。
（\(u-4=3k+b\) とすると和は \(\frac{u^2+u+4+b(3-b)}6\) で、\(b(3-b)\le2\) である。）
(2.10) の第二式と \(h_2\le6\) から \(b_1\le\frac P2+5\) なので
\[
\begin{gathered}
\beta_1\le\frac52W-u+5\le\frac{5u^2-7u+90}{12},\\
\binom u2+2-\frac{5u^2-7u+90}{12}=\frac{(u-8)^2+17(u-8)+6}{12}>0.
\end{gathered}
\]
\(\beta_1\) は整数なので \(\beta_1\le\binom u2+1\)。

*対蹠型の場合。* 内部変数を順に \(y,z,w\)（差 \(\tau,h,\tau+h\)）とする。長さと差の和を比べて、コアの中で
\[
\begin{gathered}
yz=xw,\qquad z^2=xv,\qquad zw=yv,\\
y^{h-j}w^j=x^{h-\eta-K}z^{\eta}v^K\quad(0\le j\le h)
\end{gathered}\tag{7.12}
\]
が成り立つ。ここで \(\tau+j=2K+\eta\)、\(\eta\in\{0,1\}\) である
（\(\tau+j\le2h-1\) から \(\eta+K\le h\) であり、端点変数の個数は \(h-\eta>0\)）。
したがって \(Q_C\) に残り得る語は \(z\) と \(y^{n-j}w^j\)（\(n<h\)）だけで
\[
P\le\binom{h+1}2+1.
\]
\(R\le\frac{u^2}4-u=h^2-2h\) と \(b_1\le\frac23P+\frac{10}3\) を合わせると
\[
\begin{gathered}
\beta_1\le\frac{11h^2-7h+30}6,\\
\binom{2h}2+2-\frac{11h^2-7h+30}6=\frac{(h-4)^2+9(h-4)+2}6>0.
\end{gathered}
\]
整数性から \(\beta_1\le\binom u2+1\) となる。

**命題 7.1 の証明.** \(e\ge6\) は補題 5.1、7.2、7.4、7.7 が \(u=e-1\)、\(u=e\)、\(e+1\le u\le2e-3\)、\(u\ge2e-2\) を順に覆う。
\(e=5\) は補題 5.1、7.2 と7.4節で尽くされる。補題 2.3 により (1.1) が従う。□

