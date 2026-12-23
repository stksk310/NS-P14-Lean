# 3 広い幅：最小生成元だけで割る

この章では \(e\ge3\) とし、\(G=G_S\) とおく。目標は次の命題である。

> **命題 3.1.** \(e\ge3\)、\(w\ge m-1\) なら、任意の体 \(k\) と \(i\ge1\) について
> \(\beta_i(G_S;k)\le i\binom m{i+1}=\beta_i(G_{\widetilde S};k)\)。

仮定 \(w\ge m-1\) は、比較先が \(\langle m,\ldots,2m-1\rangle\) になることにしか使わない。
左の不等式そのものは \(e\ge3\) のすべての \(S\) で証明する。

次の量を使う。
\[
\delta=m-e,\qquad B=m-1,\qquad \mathcal V=e+\frac\delta2-\frac32.\tag{3.1}
\]
\(\delta\) は「すべての剰余類が生成元になる場合」からの不足分である。
\(\delta\mathcal V\) は、後で作る数列 \(H_t\) の総和の上限になる。

**章の流れ。** 3.1–3.2節で、\(x=[t^m]\) を掛けたときに消える元を剰余類ごとに観察する。
3.3節でそれを一つの数列 \(H_t\) にまとめ、3.4節で交代和 \(c_j(G)\) を \(H_t\) で抑える。
3.5節で全変数のBetti数に戻し、3.6–3.8節で残った数値の不等式を示す。

## 3.1 ヘッド、ターミナル、ジャンプ

\(x=[t^m]\) とし、\(s\in S\) から \(s+m\) への矢印を考える。
\(\operatorname{ord}(s+m)=\operatorname{ord}(s)+1\) なら積 \(x[s]\) は生き残り、
\(\operatorname{ord}(s+m)\ge\operatorname{ord}(s)+2\) なら消える。
\[
A=G/xG,\qquad T=(0:_Gx),\qquad \mathsf S=k[Y_2,\ldots,Y_e]
\]
とおく（\(Y_i\) は \(g_i\) に対応する）。\(A\) の基底は「生きた矢印が入ってこない \(s\)」、\(T\) の基底は「出ていく矢印が消える \(s\)」である。
前者を**ヘッド**、後者を**ターミナル**と呼び、ターミナル \(\tau\) の**ジャンプ**を
\(d(\tau)=\operatorname{ord}(\tau+m)-\operatorname{ord}(\tau)\ge2\) と定める。

\(s-m\notin S\) である元（Apéry元）は必ずヘッドで、各剰余類 \(\rho\) に一つずつある。これを \(\omega_\rho\) と書く。
それ以外のヘッドは、ちょうどターミナルの次の元 \(\tau+m\) である。

![図3　例B \(S=\langle5,6,13\rangle\) の剰余3と4。横に5を足していき、縦に位数を取る。傾き1の線が生きた矢印、赤い点線が消える矢印である。13と19がターミナルで、ジャンプはどちらも2。](figures/fig3_jump.png)

非Apéryヘッドの張る部分を \(N\subset A\) とする。\(s-m\in S\) なら \(s+g_i-m\in S\) だから、\(N\) はイデアルである。
\(Q=A/N\) はApéry元 \(\omega_\rho\) を基底とする。
Apéry元の最長の書き方に \(m\) は現れず、その途中までの和も最長の書き方になっているので、\(Q\) は次数1で生成される。
\(q_s=\dim_kQ_s\)、\(a=q_2\)、\(\nu=\max\{s:q_s\ne0\}\) とおく。

**補題 3.2.** (a) \(q_0=1\)、\(q_1=e-1\)、\(\sum_{s\ge2}q_s=\delta\)、\(\nu\le\delta+1\)、\(A_2=Q_2\)。

(b) \(\tau\mapsto\tau+m\) はターミナルと非Apéryヘッドの全単射であり、\(2\le d(\tau)\le\nu\)。

(c) \(T\) の部分空間 \(D_sT=\langle\tau:d(\tau)\ge s\rangle\) と \(N\) の部分空間 \(F_sN=\langle\tau+m:d(\tau)\le s\rangle\) は
\(\mathsf S\) 部分加群であり、同じジャンプの層について、次数 \(s\) のずれを除いて
\[
D_sT/D_{s+1}T\ \cong\ F_sN/F_{s-1}N.\tag{3.2}
\]

*着想。* \(T\) と \(N\) は集合としては同じ大きさだが、加群としては一般に同型でない。
生成元を足すとジャンプは \(T\) の側では増える方向、\(N\) の側では減る方向にしか動けないからである。
しかしジャンプが変わらない場合だけを見れば、両側の作用は完全に一致する。

**証明.** (a) 次数1のApéry元は、\(m\) 以外の生成元ちょうど \(e-1\) 個である。\(\dim Q=m\) から和が \(\delta\) になる。
次数1で生成される代数の Hilbert 関数は途中で0にならないので \(\nu-1\le\delta\)。
ターミナルの次数は1以上、ジャンプは2以上だから、非Apéryヘッドの次数は3以上であり、\(A_2=Q_2\)。

(c) \(\sigma=\tau+g_i\)（\(i\ge2\)）とする。\(T\) の中で \(Y_i[\tau]\ne0\) なら
\(\operatorname{ord}(\sigma)=\operatorname{ord}(\tau)+1\)、\(\operatorname{ord}(\sigma+m)\ge\operatorname{ord}(\tau+m)+1\) なので \(d(\sigma)\ge d(\tau)\)。
\(N\) の中で \(Y_i[\tau+m]\ne0\) なら \(\operatorname{ord}(\sigma+m)=\operatorname{ord}(\tau+m)+1\)、
\(\operatorname{ord}(\sigma)\ge\operatorname{ord}(\tau)+1\) なので \(d(\sigma)\le d(\tau)\)。
これで二つの列が部分加群になる。\(d(\sigma)=d(\tau)\) のときは一方の生存が他方の生存と同値で、係数はどちらも1だから (3.2) を得る。

(b) 全単射は定義から明らか。\(Q=\mathsf S/I_Q\)、\(A=\mathsf S/I_A\) と書くと \(Q_{\nu+1}=0\) なので、\(I_Q\)、したがって \(N=I_Q/I_A\) は次数 \(\nu+1\) 以下で生成される。
生成元となるヘッド \(\tau+m\) では \(\operatorname{ord}(\tau)\ge1\) だから \(d(\tau)\le\nu\)。
ヘッドへの作用でジャンプは増えないので、この上界はすべてのヘッドに及ぶ。□

## 3.2 ジャンプの総量

ジャンプがどれだけ起こり得るかを数える。\(m\) を法とする剰余 \(\rho\) に対し、
正の差 \(g_i-m\)（\(i\ge2\)）の和で \(\rho\) を表すときの最小値を \(b_\rho\)、最小値を実現する最短の語の長さを \(l_\rho\) とする（\(b_0=l_0=0\)）。
\(s_\rho=\operatorname{ord}(\omega_\rho)\)、\(L_\rho=(\omega_\rho-b_\rho)/m\) とおく。

**補題 3.3.** \(\rho\ne0\) なら \(1\le s_\rho\le L_\rho\le l_\rho\)。各剰余類のターミナルは有限個で
\[
\sum_{\tau\equiv\rho}(d(\tau)-1)=L_\rho-s_\rho,\qquad
\sum_{\rho\ne0}(L_\rho-1)\le\delta\mathcal V.\tag{3.3}
\]

*着想。* 剰余類に沿って \(m\) を足し続けると、位数はいずれ「最小の差の和で書く」書き方に落ち着き、\(\operatorname{ord}(\omega_\rho+nm)=L_\rho+n\) になる。
出発点は \(s_\rho\) なので、途中の余分な増加の合計が \(L_\rho-s_\rho\) になる。

**証明.** \(\omega_\rho\) の最長の書き方の差の和は \(b_\rho\) 以上なので \(s_\rho\le L_\rho\)。
最小の差を持つ語の値 \(b_\rho+ml_\rho\) は \(\omega_\rho\) 以上なので \(L_\rho\le l_\rho\)。
\(n\ge l_\rho-L_\rho\) なら、最小の差の語に \(m\) を足して \(\omega_\rho+nm\) の長さ \(L_\rho+n\) の書き方が得られる。
もっと長い書き方は \(b_\rho\) より小さい差の和を与えるので存在しない。よって \(\operatorname{ord}(\omega_\rho+nm)=L_\rho+n\)。
位数の増加から1を引いた量を \(n\) について足せば、最初の等式になる。

二つ目を示す。最小の差の語の途中までの語も最小の差の語であり、通る剰余はすべて異なる（同じ剰余を二度通れば、間の正の差を除ける）。
語に一文字加えると、Apéry元の最小性から \(L\) は高々1しか増えない。
行き先が生成元の剰余なら、\(L\) は増えない。最初の一文字では \(L=1\) になるだけであり、それ以後に増えたとすると、
その生成元が0でない二つの元の和に等しくなってしまうからである。
異なる生成元の剰余は異なるので、生成元の剰余は \(e-1\) 個、それ以外の0でない剰余は \(m-1-(e-1)=\delta\) 個ある。
ゆえに一つの経路で \(L\) が増える回数は \(\delta\) 以下である。
また剰余を \(b_\rho\) の小さい順に \(\rho_1,\rho_2,\ldots\) と並べると、\(\rho_k\) への経路は最初の \(k\) 個だけを通る。
以上から \(L_{\rho_k}-1\le\min(\delta,k-1)\) であり、
\(\sum_{k=1}^{m-1}\min(\delta,k-1)=\delta(e+\delta/2-3/2)=\delta\mathcal V\)。□

**例Bで確かめる。** \(S=\langle5,6,13\rangle\) では \(\delta=2\)、\(\mathcal V=5/2\) である。差は1と8。
剰余3では \(\omega=13\)、\(b=3=1+1+1\)、\(L=2\)、\(s=1\)。剰余4では \(\omega=19\)、\(b=4\)、\(L=3\)、\(s=2\)。
余分な増加はそれぞれ1で、図3のジャンプ2（\(d-1=1\)）に一致する。総和 \(\sum(L_\rho-1)=0+1+1+2=4\) は \(\delta\mathcal V=5\) 以下である。

## 3.3 一つの切断と一つの数列

\(A\) は変数が \(e-1\) 個あって扱いにくい。そこで少数の一次形式で割り、次数2以上を消す。
\(p\) を \(\binom{p+1}2\le a\) を満たす最大の整数とし、\(r=\max(2,p)\) とおく。

**補題 3.4.** 必要なら \(k\) を無限体に拡大すると、独立な一次形式 \(\lambda_1,\ldots,\lambda_r\in\mathsf S_1\) を選んで
\((A/(\lambda_1,\ldots,\lambda_r)A)_{\ge2}=0\) とできる。\(2\le r\le e-1\) であり、\(r\ge3\) なら
\[
a_r:=\binom{r+1}2\le a\le\delta.\tag{3.4}
\]

**証明.** Green の定理により、\(a=\binom{p+1}2+b\)（\(0\le b\le p\)）なら、\(n\le p\) 本の一般の一次形式で割った後の次数2の次元は
\(\binom{p+1-n}2+(b-n)_+\) 以下になり、\(n=p\) で0になる。次数1で生成されるので、それより上の次数も消える。
\(p<2\) なら2本に増やす。\(a\le\binom e2\) から \(p\le e-1\)、また \(a=q_2\le\delta\) である。□

体の拡大はBetti数を変えない（補題 2.1(b)）。以後、この一次形式を固定し、\(\Lambda=k[\lambda_1,\ldots,\lambda_r]\) とおく。

ジャンプの列 \(F_s=F_sN\)（\(F_1=0\)、\(F_\nu=N\)）を使って、\(2\le s\le\nu\) に対し
\[
U_s=A/F_{s-1},\quad X_s=(U_s)_{\ge s},\quad M_s=(U_s)_{\ge s+1},\quad K_s=F_s/F_{s-1}
\]
とおく。ジャンプ \(s\) のヘッドの次数は \(s+1\) 以上なので \(K_s\subset M_s\) であり、\(U_s/K_s=U_{s+1}\) から完全列
\[
0\to K_s\to M_s\to X_{s+1}\to0,\qquad X_{\nu+1}=0\tag{3.5}
\]
が得られる。これは \(X_2\) から始めて、ジャンプの小さい層を一枚ずつはがしていく塔である。

**補題 3.5.** \(X_s\)、\(M_s\) は \(\Lambda\) 上、それぞれ次数 \(s\)、\(s+1\) だけで生成される。
\(H_t=\sum_{s=2}^\nu\dim_k(X_s)_{s+t}\)、\(\Sigma=\sum_tH_t\) とおくと
\[
\begin{gathered}
H_0=\delta,\qquad 0\le H_t\le B,\qquad \Sigma\le\delta\mathcal V,\\
H_1\le B-a,\qquad H_1\le r\delta.
\end{gathered}\tag{3.6}
\]
\(\delta=0\) のときは塔は空で、\(H_t=0\) である。

**証明.** 切断によって \(A/(\lambda)A\) は次数1以下なので、\(A\) とその商 \(U_s\) は \(\Lambda\) 上、次数0と1で生成される。
したがって、ある次数以上を取り出した部分はその最低次数で生成される。

\(H_t\) を剰余類ごとに数える。次数 \(s_\rho\) のApéry元は \(2\le s\le s_\rho\) の \(X_s\) に現れるので、
\(t=s_\rho-s\) が区間 \([0,s_\rho-2]\) を一度ずつ動く。
次数 \(n\)、ジャンプ \(d\) のターミナルに対応するヘッドは次数 \(n+d\) で、\(2\le s\le d\) に現れ、区間 \([n,n+d-2]\) を動く。
同じ剰余類では、最初のターミナルの次数は \(s_\rho\) 以上、次のターミナルの次数は \(n+d\) 以上なので、これらの区間は重ならない。
剰余0にはターミナルがなく、寄与もない。よって \(H_t\le m-1=B\) であり、(3.3) から
\[
\Sigma=\sum_{\rho\ne0}\Bigl[(s_\rho-1)+\sum_{\tau\equiv\rho}(d(\tau)-1)\Bigr]=\sum_{\rho\ne0}(L_\rho-1)\le\delta\mathcal V.
\]
\(t=0\) を数えるのは次数2以上のApéry元だけなので \(H_0=\delta\)。
\(t=1\) を数えるのは、次数3以上のApéry元 \(\delta-a\) 個と、次数1のターミナル高々 \(e-1\) 個なので \(H_1\le\delta-a+e-1=B-a\)。
最後に、\(X_s\) は \(q_s\) 個の元で生成されるから \(\dim(X_s)_{s+1}\le rq_s\) であり、足して \(H_1\le r\delta\)。□

例Bでは \(\nu=2\) なので \(X_2=A_{\ge2}\) だけが現れ、\((H_0,H_1,H_2)=(2,1,1)\) となる。

## 3.4 交代和の評価

\(\Lambda'=k[x,\lambda_1,\ldots,\lambda_r]\) とし、\(c_j(G)=c_j^{\Lambda'}(G)\) と書く。

**補題 3.6.** \(1\le j\le r\) について
\[
c_j(G)\le L_j+\sum_{t\ge0}W_j(t)H_t,\qquad L_j=(e-1)\binom{r-1}j-\binom{r-1}{j+1},\tag{3.7}
\]
ただし
\[
\begin{gathered}
W_1(0)=r-1,\quad W_1(1)=\tfrac{r+1}2,\quad W_1(t)=\tfrac{r-1}{t+1}\ (t\ge2),\\
W_j(0)=\binom{r-1}j,\quad W_j(t)=\frac{j\binom{r-1}j}{t+j}+\frac{(j-1)\binom{r-1}{j-1}}{t+j-2}\ (j\ge2,\ t\ge1).
\end{gathered}
\]

**証明.** 先に \(x\) について Koszul ホモロジーを取ると、\(A\) と \(T\)（次数のずれを除く）の2行だけが残る。
残る微分は \(\operatorname{Tor}_i^\Lambda(A,k)\to\operatorname{Tor}_{i-2}^\Lambda(T,k)\) だけで、その階数を \(\rho_i\) とすると
\(b_i(G)=b_i^\Lambda(A)+b_{i-1}^\Lambda(T)-\rho_i-\rho_{i+1}\)。交代和を取れば
\[
c_j(G)=c_j^\Lambda(A)+c_{j-1}^\Lambda(T)-\rho_{j+1}\le c_j^\Lambda(A)+c_{j-1}^\Lambda(T).
\]
ここで補題 2.6 を三回使う。まず \(A/X_2\) は次数1以下の \(\Lambda/\Lambda_+^2\oplus k(-1)^{e-1-r}\) と同型で、その \(c_j\) は \(L_j\) である。よって
\(c_j^\Lambda(A)\le L_j+c_j^\Lambda(X_2)\)。
次に \(T\) をジャンプの層に分け、(3.2) で \(K_s\) に置き換えると \(c_{j-1}^\Lambda(T)\le\sum_sc_{j-1}^\Lambda(K_s)\)。
最後に (3.5) から \(c_{j-1}^\Lambda(K_s)\le c_{j-1}^\Lambda(M_s)+c_j^\Lambda(X_{s+1})\)。
\(X_{\nu+1}=0\) なので、\(X_s\) の項は \(s=2,\ldots,\nu\) をちょうど一巡し、
\[
c_j(G)\le L_j+\sum_{s=2}^\nu\bigl(c_j^\Lambda(X_s)+c_{j-1}^\Lambda(M_s)\bigr).
\]
\(j\ge2\) では補題 2.4 を両方に使う。\(M_s\) の Hilbert 関数は \(X_s\) より一つ先から始まるので、第二項の分母は \((t-1)+(j-1)=t+j-2\) になる。
\(j=1\) では \(c_0^\Lambda(M_s)=\dim(X_s)_{s+1}\) なので、その和はちょうど \(H_1\) である。
\(j=r\) では \(c_r^\Lambda(X_s)=0\) を使えば同じ式になる。□

補題 3.2(c) が効くのは二段目である。\(T\) を別に評価せず \(K_s\) に置き換えたので、(3.7) には \(A\) から作った一つの数列 \(H_t\) しか現れない。

## 3.5 全変数のBetti数へ戻す

\(q=e-r\) とし（この章だけの記号で、2.5節の \(q\) とは異なる）
\[
R_j(n)=(q+j)\binom{n+r-1}j+j\binom{n+r-1}{j+1}
\]
とおく。

**補題 3.7.** すべての \(1\le j\le r\) で \(c_j(G)\le R_j(\delta)\) なら、すべての \(i\ge1\) で \(\beta_i(G)\le i\binom m{i+1}\)。さらに
\[
R_j(\delta)-L_j\ge\delta(\mathcal V+1)\binom{r-1}{j-1}\qquad(j\ge1).\tag{3.8}
\]

**証明.** 残りの変数を \(Z=(Z_1,\ldots,Z_{q-1})\) とする。\(G/(x,\lambda)G\) は次数1以下で、\(k[Z]/(Z)^2\) に同型、次元は \(q\) である。
したがって \(G\) は \(\Lambda'\) 上 \(q\) 個の元で生成される。
\(G\) の Krull 次元は1、\(\Lambda'\) は \(r+1\ge3\) 変数なので、\(G\) の階数は0である。
\(\mathcal C(z)=\sum_{j=1}^rc_j(G)z^j\) とおくと、\(\Lambda'\) 上のBetti多項式は \((1+z)(q+\mathcal C(z))\) になる。

\(T_n(z)=1+\sum_{i\ge1}i\binom n{i+1}z^i\) とおく。これは \(k[Z_1,\ldots,Z_{n-1}]/(Z)^2\) のBetti多項式である。
\((x,\lambda)\) と \(Z\) の二重 Koszul 複体で前者のホモロジーを先に取る。
第0行は \(k[Z]/(Z)^2\) の Tor なので正確に \(T_q(z)\) を与え、残りの行は鎖の次元で抑える。係数ごとの不等式を \(\preceq\) と書くと
\[
\sum_i\beta_i(G)z^i\preceq T_q+(1+z)^{q-1}\bigl[(1+z)(q+\mathcal C)-q\bigr]=T_{q+1}+(1+z)^q\,\mathcal C(z).\tag{3.9}
\]
最後の等式には \(T_{n+1}-T_n=nz(1+z)^{n-1}\)（\(n=q\)）を使った。同じ差分を \(q+1\) から \(m-1\) まで足すと
\[
T_m-T_{q+1}=(1+z)^q\sum_{h=0}^{\delta+r-2}(q+1+h)z(1+z)^h=(1+z)^q\sum_{j\ge1}R_j(\delta)z^j.\tag{3.10}
\]
二つを比べれば最初の主張が出る。\(j>r\) の係数は右辺だけに非負で残る。

(3.8) は、\(R_j(0)=L_j\) と
\[
R_j(n+1)-R_j(n)=(e+n)\binom{n+r-1}{j-1}\ge(e+n)\binom{r-1}{j-1}
\]
を \(n=0,\ldots,\delta-1\) で足し、\(e\delta+\delta(\delta-1)/2=\delta(\mathcal V+1)\) を使えばよい。□

(3.9) の第0行を鎖の次元 \(q(1+z)^{q-1}\) で粗く抑えると、余裕が足りなくなる。ここだけは正確に計算する必要がある。

## 3.6 残る不等式

補題 3.6 と (3.8) により、残るのは
\[
\sum_tW_j(t)H_t\le\delta(\mathcal V+1)\binom{r-1}{j-1}\qquad(1\le j\le r)\tag{3.11}
\]
である。数列 \(H_t\) について使うのは (3.6) だけであり、以後は純粋に数値の問題になる。

**\(r=2\)。** \(j=1\) の左辺は、\(H_1\le\Sigma-\delta\) を使えば \(\frac32\Sigma-\frac12\delta\) 以下、\(H_1\le2\delta\) を使えば \(\frac52\delta+\frac12\Sigma\) 以下。
\(\mathcal V\le3\) なら前者、\(\mathcal V\ge3\) なら後者が \(\delta(\mathcal V+1)\) 以下になる。
\(j=2\) の左辺は \(\sum_{t\ge1}H_t/t\le\Sigma-\delta\)。

**\(r=3\)。** \(e\ge4\)、\(\delta\ge a\ge6\)、\(\mathcal V\ge11/2\) である。
\(j=1\) の左辺は \(\frac43\delta+\frac43H_1+\frac23\Sigma\) 以下で、\(H_1\le B-6\) を使った残りの余裕の3倍は、\(n=\delta-6\)、\(s=e-4\) として
\[
\delta(\mathcal V-1)-4(B-6)=ns+\tfrac12n^2+\tfrac72n+2s+15>0.
\]
\(j=2\) では \(W_2(0)=1\)、\(W_2(1)=\frac83\)、\(W_2(t)\le\frac32\)（\(t\ge2\)）と \(H_1\le3\delta\) から、左辺は
\(\frac32\Sigma-\frac12\delta+\frac76H_1\le\frac32\Sigma+3\delta\le2\delta(\mathcal V+1)\)。
\(j=3\) では \(W_3(0)=0\)、\(W_3(t)=2/(t+1)\le1\) から \(\Sigma-\delta\) 以下。

**\(r\ge4\)。** 重みを \(\binom{r-1}{j-1}\) で割ると、すべての \(j\) で \(j=1\) の重み以下になる。
実際 \(t=0\) では \((r-j)/j\le r-1\)、\(t=1\) では \((r+1)/(j+1)\le(r+1)/2\)。
\(t\ge2\) では \(\frac{r-j}{t+j}+\frac{j-1}{t+j-2}\) となり、\(j\ge3\) なら両分母が \(t+1\) 以上だから \(\frac{r-1}{t+1}\) 以下、
\(j=2\) ならその差は \(\frac{2-(r-3)t}{t(t+1)(t+2)}\le0\) である。
よって一つの不等式
\[
\Phi:=(r-1)\delta+\frac{r+1}2H_1+\sum_{t\ge2}\frac{r-1}{t+1}H_t\ \le\ \delta(\mathcal V+1)\tag{3.12}
\]
を示せば、すべての \(j\) が同時に済む。

## 3.7 打ち切りの等式

\(\Phi\) の重みは \(t\) とともに小さくなる。\(H_t\) には、各項の上限 \(B\) と総和の上限 \(\delta\mathcal V\) の二つの制約がある。
重みの大きいところでは前者、小さいところでは後者を使うのがよい。境目を \(n\) とする。

\(\mathcal H_n=\sum_{j=1}^n1/j\) とし、\(a_r=\binom{r+1}2\)、整数 \(n\ge r\) に対して
\[
\alpha=\frac{r-1}{n+1},\qquad\beta=1-\alpha,\qquad c=\frac{r+1}2-\alpha
\]
とおく。全重みから \(\alpha\) を引き、引いた分には \(\Sigma\le\delta\mathcal V\)、\(t=0,1\) には \(H_0=\delta\) と \(H_1\le B-a_r\)、
\(2\le t<n\) には \(H_t\le B\) を使う。\(t\ge n\) の残りの重みは0以下なので捨てる。すると
\[
\Phi\le\mathcal U(e,\delta):=\alpha\delta\mathcal V+(r-1-\alpha)\delta+c(B-a_r)+B\sum_{t=2}^{n-1}\Bigl(\frac{r-1}{t+1}-\alpha\Bigr).\tag{3.13}
\]
余裕を \(\mathcal G(e,\delta)=\delta(\mathcal V+1)-\mathcal U(e,\delta)\) とおく（\(\mathcal V\)、\(B\) は \(e,\delta\) の式と見る）。

**補題 3.8.** 基点 \(e_0\) について \(g=\mathcal G(e_0,a_r)\)、\(\mathsf a=\mathcal G(e_0+1,a_r)-g\)、\(\mathsf b=\mathcal G(e_0,a_r+1)-g\) とおくと、有理数 \(s,t\) に対し
\[
\mathcal G(e_0+s,a_r+t)=g+s\,\mathsf a+t\,\mathsf b+\beta\left(\frac{t(t-1)}2+st\right),\tag{3.14}
\]
\[
\mathsf a=a_r-1-(r-1)\left(\mathcal H_n-2+\frac{a_r+2}{n+1}\right).\tag{3.15}
\]

**証明.** (3.13) の有限和を足すと
\[
\mathcal U=B+(r-1)\left[\delta+\frac{\delta(\mathcal V-1)}{n+1}+B\left(\mathcal H_n-2+\frac2{n+1}\right)\right]-c\,a_r.
\]
\(\mathcal G\) は \(e\) の一次式、\(\delta\) の二次式で、\(e\delta\) の係数は \(\beta\)、\(\delta^2\) の係数は \(\beta/2\) である。
これを基点のまわりで書き直せば (3.14) になる。□

(3.14) により、基点と二方向の差分という三つの数だけを調べれば、無限個の \((e,\delta)\) が一度に分かる。

**\(4\le r\le8\)。** \(e_0=r+1\)、\(s=e-r-1\)、\(t=\delta-a_r\) とする。(3.4) と \(r\le e-1\) から、これらは非負整数である。
次の \(n\) を選ぶ。最後の三列は共通の正の分母 \(\ell\) を掛けた値である。

| \(r\) | \(a_r\) | \(n\) | \(\ell\) | \(\ell g\) | \(\ell\mathsf a\) | \(\ell\mathsf b\) |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 10 | 7 | 280 | 2443 | 762 | 1007 |
| 5 | 15 | 10 | 6930 | 39380 | 28429 | 32209 |
| 6 | 21 | 13 | 72072 | −7479 | 424147 | 439591 |
| 7 | 28 | 17 | 2042040 | −12196485 | 17076937 | 17076937 |
| 8 | 36 | 21 | 739024 | −5070732 | 8418651 | 8250691 |

どの行でも \(\mathsf a,\mathsf b,\beta>0\)、\(g+\mathsf a>0\)、\(g+\mathsf b>0\) である。
よって \(r=4,5\) では常に、\(r=6,7,8\) では \((s,t)\ne(0,0)\) のとき \(\mathcal G>0\) となる。
残る \(s=t=0\)、つまり \(e=r+1\)、\(\delta=a_r\) は、次の補題により実際の半群では起こらない。

**補題 3.9.** \(a=\binom e2\) なら \(\delta\ge(e-1)^2\)。

*着想。* 次数2の積がすべて異なるなら、生成元の剰余は「二つの和がすべて異なる集合」（Sidon集合）になる。すると差もすべて異なるので、\(m\) は大きくなければならない。

**証明.** \(m\) 以外の \(e-1\) 個の生成元から作る次数2の単項式は \(\binom e2\) 個あり、\(Q_2\) を張る。
次元が等しいので、これらは相異なるApéry元を与える。
\(\mathcal B=\{0,g_2,\ldots,g_e\}\) の剰余を考える。異なるApéry元は異なる剰余を持つので、\(\mathcal B\) の二項和（順序を無視し、反復を許す）の剰余はすべて異なる。
\(b-c\equiv b'-c'\) なら \(b+c'\equiv b'+c\) だから、\(b=c\) または \((b,c)=(b',c')\)。
したがって \(e(e-1)\) 個の順序対の差は相異なる0でない剰余であり、\(m-1\ge e(e-1)\)。□

\(e=r+1\) のとき \(a\ge a_r=\binom e2\) なので補題が使え、\(\delta\ge r^2>a_r\) となって \(t=0\) に反する。

## 3.8 大きい \(r\)

\(r\ge9\) では打ち切りを \(n=D_r:=\lfloor a_r/2\rfloor+1\) と選ぶ。
調和和 \(\mathcal H_{D_r}\) は \(r\) の対数程度でしか増えないので、一次関数で抑えられる。
\(e\ge r+1\ge10\) だから、基点は \(e_0=10\) とする。以下 \(a=a_r\)、\(D=D_r\) と書く。床関数については
\[
a+1\le2D\le a+2\tag{3.16}
\]
だけを使う。

**調和和の上界。** \(b(r)=\frac r4+1+\frac9{2r}\) とすると、\(r\ge10\) で \(\mathcal H_{D_r}<b(r)\) である。
実際 (3.16) と \(a_{r+1}=a_r+r+1\) から \(2(D_{r+1}-D_r)\le r+2\)、\(2(D_r+1)\ge a_r+3\) なので
\[
\mathcal H_{D_{r+1}}-\mathcal H_{D_r}\le\frac{D_{r+1}-D_r}{D_r+1}\le\frac{r+2}{a_r+3}.
\]
\(y=r-10\) とおくと
\[
b(r+1)-b(r)-\frac{r+2}{a_r+3}=\frac{y^4+34y^3+385y^2+1472y+112}{4r(r+1)(r^2+r+6)}>0
\]
であり、\(D_{10}=28\) で \(b(10)-\mathcal H_{28}=\frac{1833472237}{80313433200}>0\)。帰納法で主張が従う。

**基点の値。** (3.13) を整理すると \(g_0:=\mathcal G(10,a)=(r-1)(a+9)(\theta_r-\mathcal H_D)\)、
\[
\theta_r=\frac{a(a+22-r)}{2(r-1)(a+9)}+\frac{2r-3}{r-1}-\frac{a(a+21)+36}{2(D+1)(a+9)}.
\]
最後の分母を (3.16) により \((a+3)(a+9)\) に置き換えたものを \(\theta_r^-\) とすると、\(\theta_r^-\le\theta_r\) であり、\(r\ge10\) で
\[
\theta_r^--b(r)=\frac{r^3[(r-10)(2r+15)+2]+r[111(r-10)+210]+972}{2r(r-1)(r^2+r+6)(r^2+r+18)}>0.
\]
よって \(g_0>0\)。\(r=9\) では \(a=45\)、\(D=23\) を直接代入して \(g_0=\frac{5845533}{7436429}>0\)。

**二方向の差分。** 補題 3.8 の \(\mathsf a\) と、\(\mathsf b_0=\mathcal G(10,a+1)-g_0\) について
\[
g_0=(a+9)\mathsf a+\mathsf c,\qquad \mathsf b_0=\mathsf a+11-r-8\alpha,\qquad
\mathsf c=\frac{a[-a(D-r+2)-D(r-4)+3]}{2(D+1)}
\]
が成り立つ。\(r\ge9\) では \(a\ge4r\)、\(D\ge r\) だから角括弧は \(-2a+3<0\) 以下で、\(\mathsf c<0\)、したがって \(\mathsf a>-\mathsf c/(a+9)>0\)。さらに
\[
-\frac{\mathsf c}{a+9}+11-r-8\alpha=\psi+\frac{(2D-a-1)(r-1)(a^2+17a+144)}{2(a+9)(D+1)(a+3)},
\]
\[
\psi=\frac a2-\frac{3r}2+\frac{11}2+\frac{3(5r+31)}{2(a+9)}-\frac{17(r-1)}{a+3}
\]
であり、(3.16) から右辺の第二項は非負である。\(a\ge4r\) から \(\psi>\frac{11}2-\frac{17}4=\frac54\)。よって \(\mathsf b_0>\frac54\)。

(3.14) を \(e_0=10\) で書き直すと、\(s,t\ge0\) に対し
\[
\mathcal G(10+s,a+t)=g_0+s\,\mathsf a+t\Bigl(\mathsf b_0-\frac\beta2\Bigr)+\beta\Bigl(\frac{t^2}2+st\Bigr)>0
\]
となる（\(0<\beta<1\)）。これで (3.12) が \(r\ge9\) でも示された。

**命題 3.1 の証明.** 3.6–3.8節で (3.11) がすべての \(r\) について示された。
補題 3.6 と (3.8) から \(c_j(G)\le R_j(\delta)\)（\(1\le j\le r\)）となり、補題 3.7 から \(\beta_i(G)\le i\binom m{i+1}\) を得る。
\(w\ge m-1\) なら比較先は \(v=m-1\) で、(2.4) により右辺に等しい。体の拡大はBetti数を変えない。□

