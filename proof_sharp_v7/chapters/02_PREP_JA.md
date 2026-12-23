# 2 準備

## 2.1 約束

二項係数 \(\binom ab\) は、\(b<0\) または \(b>a\) のとき 0 とする。\((a)_+=\max(a,0)\) と書く。
不等式に現れる分数の重みは、個数や次元という整数を比べるための有理数であり、体 \(k\) の中で割り算をしているのではない。
したがって標数の制限は生じない。
次数付き加群の \(\beta_i\)、\(b_i\) は、内部次数について合計したBetti数（total Betti数）を表す。

以下、\(G_S\) を \(G\) とも書き、\(k\) を略すことがある。

## 2.2 引用する定理

次の六つは証明せずに使う。いずれも任意の体、または任意の有限アーベル群で成り立つ版である。

- **[Green]** 無限体上の標準次数付き代数を一般の一次形式で割ったときの、次数2の次元の上界。[Ca] §1 (1.1) に任意標数の形で再掲されている。3.3節で使う。
- **[BHP, EK]** 同じ Hilbert 関数を持つ商のうち、lex イデアルによる商のBetti数が最大である（Bigatti、Hulett、正標数は Pardue）。
  lex イデアルの極小生成元 \(\mu\) は、最大変数の番号を \(\max(\mu)\) として、商の第 \(i\) Betti数に \(\binom{\max(\mu)-1}{i-1}\) だけ寄与する（Eliahou–Kervaire）。
  [JV] §2.2 Lemmas 2–3 にまとめられている。7.2節で使う。
- **[Kneser]** 有限アーベル群の空でない部分集合 \(A,B\) と \(H=\operatorname{Stab}(A+B)\) について
  \(\lvert A+B\rvert\ge\lvert A+H\rvert+\lvert B+H\rvert-\lvert H\rvert\)。証明は [De] にある。6章と7章で使う。
- **[GSS]** 最小生成系が算術列である半群環のBetti数の公式（[GSS] Theorem 4.1）。
- **[HS]** 算術列で生成される半群では、半群環と接錐のBetti数が一致する（[HS] Proposition 2.5）。
- **[SC]** 位数 \(u\) の巡回群の零和自由列（空でない部分列の和が0にならない列）の長さが \(u/2\) を超えるとき、
  ある可逆元を全項に掛けると、\(1,\ldots,u-1\) の代表元の総和を \(u-1\) 以下にできる（[SC] Theorem 8）。6.3節で使う。

このほか、Koszul複体、Tor の長完全列、Hilbert のシジジー定理、有界二重複体のスペクトル系列、Gröbner 基底といった標準的な道具を使う。

## 2.3 位数と接錐の基底

\(s\in S\) を最小生成元の和で書くときの最大の長さを \(\operatorname{ord}(s)\) と書き、\(s\) の**位数**と呼ぶ。
接錐はこの関数だけで決まる。

**補題 2.1.** (a) \(G\) の次数 \(n\) の部分は、\(\operatorname{ord}(s)=n\) である \(s\in S\) に対応する元 \([s]\) を基底に持ち、積は
\[
[s][s']=\begin{cases}[s+s']&(\operatorname{ord}(s+s')=\operatorname{ord}(s)+\operatorname{ord}(s')),\\0&(\operatorname{ord}(s+s')>\operatorname{ord}(s)+\operatorname{ord}(s')).\end{cases}\tag{2.1}
\]
多項式の環 \(k[t^S]\) から作っても、完備な環 \(k[[t^S]]\) から作っても、同じ次数付き代数が得られる。

(b) 体の拡大 \(K/k\) でBetti数は変わらない。

**証明.** \(\mathfrak m^n\) は、位数 \(n\) 以上の元だけを台に持つ級数の全体である。
実際、位数 \(n\) 以上の指数は、長さ \(n\) の生成元の積のどれかで割り切れる。そのような積は有限個なので、
級数の各項をどれか一つの積に割り当ててまとめれば、\(\mathfrak m^n\) の元として書ける。
したがって \(\mathfrak m^n/\mathfrak m^{n+1}\) には位数がちょうど \(n\) の単項式が残る。
\(s=b+\ell m\)（\(b\) は \(s\) の剰余類での最小元）と書くと \(\operatorname{ord}(s)\ge\ell\) だから、これは有限個である。
積の規則は位数の加法性からただちに従い、多項式の環でも完備な環でも同じになる。
(b) は、最小自由分解に \(K\) を掛けても完全なままであり、微分の成分が斉次極大イデアルに入るという最小性も保たれることによる。□

本稿で「\([s][s']=0\)」が起こるのは、いつも「\(s+s'\) にもっと長い書き方がある」ときである。

## 2.4 比較先のBetti数

\(S\ne\mathbb N\) とすると \(m\ge2\)、\(w\ge1\) である。
\[
v=\min(w,m-1),\qquad D=v-\bigl((m-1)\bmod v\bigr)\in\{1,\ldots,v\}
\]
とおく。

**命題 2.2.** \(\widetilde S\) の最小生成系は \(m,m+1,\ldots,m+v\) であり、\(i\ge1\) について
\[
\beta_i(G_{\widetilde S};k)=F_i(m,v):=i\binom v{i+1}+
\begin{cases}(D+1-i)\binom v{i-1}&(i\le D),\\(i-D)\binom vi&(i>D).\end{cases}\tag{2.2}
\]
\(1\le i\le v\) のとき
\[
F_i(m,v)\ge F_i^{\min}(v):=i\binom v{i+1}+\min\left\{\binom v{i-1},\binom vi\right\}\tag{2.3}
\]
であり、\(i\) を固定すると \(F_i^{\min}(v)\) は \(v\ge i\) で非減少である。また
\[
F_i(m,m-1)=i\binom m{i+1}.\tag{2.4}
\]

**証明.** \(w<m-1\) なら、\(m,\ldots,m+w\) はどれも \(2m\) 未満なので分解できない。
\(w\ge m-1\) なら \(m,\ldots,2m-1\) が \(m\) 以上のすべての整数を生成し、それより大きい生成元は不要である。
公差1の算術列に [GSS] と [HS] を使うと (2.2) を得る。[GSS] で \(m=av+b\)（\(1\le b\le v\)）と書くときの \(b\) が \(v-D+1\) にあたる。
\(i\le D\) の補正は \(\binom v{i-1}\) 以上、\(i>D\) の補正は \(\binom vi\) 以上なので (2.3) が従う。
二項係数は \(v\) について非減少だから、単調性も分かる。\(v=m-1\) なら \(D=v\) で、Pascal の等式から (2.4) になる。□

第5–7章で実際に比べる下界を書き出しておく（いずれも (2.3) の言い換えである）。
\[
\begin{gathered}
F_1\ge\binom v2+1\ (v\ge1),\qquad F_2\ge2\binom v3+v\ (v\ge3),\\
F_3\ge3\binom v4+\binom v2\ (v\ge5),\qquad F_4\ge4\binom v5\ (v\ge4).
\end{gathered}\tag{2.5}
\]

## 2.5 狭い幅の正規化

**補題 2.3.** \(e\ge3\)、\(w\le m-2\) とする。\(d=\gcd(g_2-m,\ldots,g_e-m)\)、\(u=w/d\)、\(q=e-2\) とおくと
\[
S=\langle m,\ m+da_1,\ \ldots,\ m+da_q,\ m+du\rangle,\qquad 0<a_1<\cdots<a_q<u,\tag{2.6}
\]
\[
\gcd(a_1,\ldots,a_q,u)=\gcd(m,d)=1,\qquad u\ge q+1,\qquad m\ge du+2.\tag{2.7}
\]
さらに、\(1\le i\le u\) について \(\beta_i(G_S)\le F_i^{\min}(u)\) が示せれば、その \(i\) で (1.1) が成り立つ。

**証明.** 各 \(g_j-m\) を \(d\) で割れば (2.6) の形になる。\(d\) の定め方から割った後の最大公約数は1であり、
\(\gcd(m,d)=\gcd(g_1,\ldots,g_e)=1\) である。\(q\) 個の異なる整数が \(1,\ldots,u-1\) に入るので \(u\ge q+1\)。
最後の主張は、比較先の \(v\) が \(w=du\ge u\) であることと、\(F_i^{\min}\) の単調性から従う。□

これは同じ半群の書き方を整えただけで、半群も接錐も変えていない。
比較先の幅は \(u\) ではなく \(du\) のままであり、\(d\ge2\) なら右辺にはその分の余裕がある。

## 2.6 共通の道具

有限個の変数の多項式環 \(\Lambda\) 上の有限生成次数付き加群 \(Z\) に対し
\[
b_i^\Lambda(Z)=\dim_k\operatorname{Tor}_i^\Lambda(Z,k),\qquad
c_j^\Lambda(Z)=\sum_{i=0}^j(-1)^{j-i}b_i^\Lambda(Z)
\]
とおく。\(c_j\) はBetti数の交代和である。\(Z\) の階数が0なら、\(c_j\) は最小自由分解の \(j+1\) 番目のシジジーの階数に等しいので非負である。
また \(b_i=c_i+c_{i-1}\) であるから、\(c_j\) を抑えればBetti数が抑えられる。

**補題 2.4（調和評価）.** \(\Lambda\) を \(r\ge1\) 変数の多項式環とし、\(Z\) を次数 \(b\) だけで生成される有限次元の次数付き \(\Lambda\) 加群とする。
\(h_t=\dim_kZ_{b+t}\) とおくと、\(1\le j<r\) について
\[
c_j^\Lambda(Z)\le\binom{r-1}j\sum_{t\ge0}\frac j{t+j}\,h_t.\tag{2.8}
\]
また \(c_0^\Lambda(Z)=h_0\)、\(c_r^\Lambda(Z)=0\) である。

*着想。* 分解の複雑さは Koszul 複体の境界写像の階数が大きいほど小さくなる。
単項式 \(\eta\) の変数を一つ外して外積へ移すと、\(\pm1\) が対角に並ぶ小行列が見つかる。
どの変数を外すかは多重次数ごとに一つしか選べないので、指数に比例した確率で選んで平均する。すると係数 \(t/(t+j)\) が現れる。

**証明.** 次数をずらして \(b=0\) とする。\(\Lambda^{h_0}\to Z\) の核の初期加群を取り、標準単項式で張られる商
\(Z^*=\bigoplus_a\Lambda/I_a\) を作る。標準単項式は \(Z\) と \(Z^*\) の共通の基底になる。
Koszul複体の基底 \(\eta\otimes e_F\) に単項式 \(\eta\prod_{f\in F}x_f\) という札を付けて並べると、
標準単項式への書き直しは札を上げないので、\(Z\) の境界行列は区分三角行列になり、対角の区分は \(Z^*\) の境界行列に等しい。
各対角区分の最大小行列をつなげば、\(Z\) の境界の階数は \(Z^*\) の階数以上だと分かる。各項の次元は両者で等しい。

そこで単項式商 \(\Lambda/I\) を考える。次数 \(t\) の標準単項式の集合を \(D_t\) とする。
境界 \(\partial_{j+1}\) のうち、次数 \(t-1\) の係数から次数 \(t\) の係数への部分を、多重次数 \(\alpha\)（\(\lvert\alpha\rvert=t+j\)）ごとに見る。
行は \(\eta\in D_t\) と \(\lvert F\rvert=j\) の組で、\(\eta\prod_{f\in F}x_f=x^\alpha\) を満たすものである。
\(\alpha\) の台に入る番号 \(c\) を一つ固定する。\(c\notin F\) である行 \((\eta,F)\) に、列 \((\eta/x_c,\,F\cup\{c\})\) を対応させる。
標準単項式の約数は標準だから、この列は存在する。
この列の行き先のうち、外積に \(c\) を含まないのは \((\eta,F)\) だけなので、選んだ小行列は対角成分 \(\pm1\) の対角行列になる。
したがって、この多重次数での階数は \(c\notin F\) である行の個数以上である。
これを重み \(\alpha_c/(t+j)\) で平均し、\(\alpha\) について足す。\(c\notin F\) のとき \(\alpha_c\) は \(\eta\) における \(x_c\) の指数 \(\eta_c\) に等しいから
\[
\operatorname{rank}(\partial_{j+1})\ge\sum_{t\ge0}\frac1{t+j}\sum_{\eta\in D_t}\sum_{\lvert F\rvert=j}\sum_{c\notin F}\eta_c
=\binom{r-1}j\sum_{t\ge0}\frac t{t+j}\,h_t.
\]
全境界の階数を \(\rho_i\)、\(\lambda=\dim_kZ\) とすると、\(b_i=\binom ri\lambda-\rho_i-\rho_{i+1}\) から
\(c_j=\binom{r-1}j\lambda-\rho_{j+1}\) となり、(2.8) が従う。
\(c_0\) は極小生成元の個数である。\(c_r=0\) は、有限次元加群の階数が0であることによる。□

次は、この補題を代数 \(Z=A\) に使った形である。

**補題 2.5（Artin商の評価）.** \(\mathsf Y=k[y_1,\ldots,y_q]\)、\(q\ge2\) とし、\(A=\mathsf Y/I\) を有限次元の次数付き商で \(I_1=0\) とする。
\(h_n=\dim_kA_n\)、\(P=\dim_kA\)、\(b_i=b_i^{\mathsf Y}(A)\) とおくと
\[
b_1\le q+(q-1)\sum_{n\ge1}\frac{h_n}{n+1},\tag{2.9}
\]
\[
b_1\le\frac{q-1}3P+\frac{(q+1)(q+2)}6,\qquad
b_1\le\frac{q-1}4P+\frac{(q+1)^2}4+\frac{q-1}{12}h_2,\tag{2.10}
\]
\[
b_i+\binom{q+1}{i+1}\le P\binom qi\qquad(i\ge1).\tag{2.11}
\]

**証明.** \(A\) は次数0の1で生成され、\(b_0=h_0=1\) である。補題 2.4 の \(j=1\) は
\(b_1-1\le(q-1)\sum_{n\ge0}h_n/(n+1)\) となり、\(n=0\) の項を分けると (2.9) になる。
\(n\ge2\) の重みを \(1/3\) で、または \(n\ge3\) の重みを \(1/4\) で抑え、\(h_1=q\) と \(\sum h_n=P\) を使えば (2.10) を得る。

(2.11) では、Koszul 境界 \(\partial_i\) の係数次数0から1への部分を見る。各 \(i\) 元集合 \(J\) の列に行
\((y_{\min J},\,J\setminus\{\min J\})\) を選ぶ。この行は他の列には現れず、変数の像は \(A_1\) で独立だから、選んだ小行列は符号付きの単位行列である。
よって \(\operatorname{rank}\partial_i\ge\binom qi\)。隣の境界にも同じことを使い、
\(b_i=P\binom qi-\operatorname{rank}\partial_i-\operatorname{rank}\partial_{i+1}\) に代入すればよい。□

**補題 2.6（完全列と交代和）.** 有限生成次数付き \(\Lambda\) 加群の完全列 \(0\to Z'\to Z\to Z''\to0\) で、どの項の階数も0のとき、\(j\ge0\) について
\[
c_j(Z)\le c_j(Z')+c_j(Z''),\qquad c_j(Z')\le c_j(Z)+c_{j+1}(Z'').\tag{2.12}
\]

**証明.** 接続写像 \(\operatorname{Tor}_{j+1}(Z'',k)\to\operatorname{Tor}_j(Z',k)\) の階数を \(\epsilon\) とすると、
長完全列の交代和から \(c_j(Z')+c_j(Z'')-c_j(Z)=\epsilon\) となる。
\(0\le\epsilon\le b_{j+1}(Z'')=c_j(Z'')+c_{j+1}(Z'')\) から両方が従う。□

