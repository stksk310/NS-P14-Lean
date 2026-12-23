# 5 生成元が3個以下の場合と算術列

## 5.1 生成元が1個、2個の場合

\(e=1\) なら \(S=\mathbb N=\widetilde S\) で、両辺は等しい。

\(e=2\) なら \(S=\langle m,n\rangle\)、\(\gcd(m,n)=1\) で、\(k[[t^S]]=k[[X,Y]]/(Y^m-X^n)\)。
\(m<n\) だから最低次の形は \(Y^m\) であり、\(G=k[X,Y]/(Y^m)\)。Betti数は \((1,1,0,\ldots)\) となる。
\(\widetilde S\ne\mathbb N\) なので \(\beta_1(G_{\widetilde S})\ge1\) であり、(1.1) が成り立つ。

## 5.2 算術列

**補題 5.1.** 狭い幅で \(u=q+1\)、つまり \(S=\langle m,m+d,\ldots,m+du\rangle\) のとき、(1.1) はすべての \(i\) で成り立つ。

これは [HS] Proposition 2.10 に含まれるが、ここで使う形を書いておく。

**証明.** \(d=1\) なら \(S=\widetilde S\)。\(d\ge2\) とする。算術列の公式から、命題 2.2 の \(D\) に当たる \(1\le c\le u\) があって
\(\beta_i(G_S)\) は (2.2) で \(v,D\) を \(u,c\) に置き換えた値になる。補正項は
\[
\begin{aligned}
(c+1-i)\binom u{i-1}&\le(u+1-i)\binom u{i-1}=i\binom ui&&(i\le c),\\
(i-c)\binom ui&\le i\binom ui&&(i>c)
\end{aligned}
\]
だから
\[
\beta_i(G_S)\le i\binom u{i+1}+i\binom ui=i\binom{u+1}{i+1}\le i\binom{du}{i+1}\le F_i(m,du).\qquad\square\tag{5.1}
\]

## 5.3 生成元が3個の場合

\(w\ge m-1\) なら命題 3.1 で終わっている。\(w\le m-2\) とする。
このとき \(q=1\) で、\(S=\langle m,m+da,m+du\rangle\)、\(\gcd(a,u)=1\) と書ける。
\(u=2\) は補題 5.1 に含まれるので、\(u\ge3\) とする。

**命題 5.2.** この場合、\(\beta_1\le P+R+1\)、\(\beta_2\le P+2R\)、\(\beta_3\le R\) であり、
\[
P\le u,\qquad R\le\sum_{n=0}^{u-1}\Bigl\lfloor\frac{n-2}2\Bigr\rfloor_+\le\binom{u-3}2.\tag{5.2}
\]
したがって (1.1) が成り立つ。

*着想。* 内部変数が \(y\) 一つしかないので、\(Q_C\) は \(k[y]/(y^P)\) であり、極小点は \(y\) の冪だけである。
端点ソークルが現れるには、\(y^n\) を \(x\) の側へ長く書き直す余地 \(L_p\) が必要で、短い冪からは生じない。

**証明.** 補題 4.2 により極小点は \(y^n\)（\(n<u\)）のどれかなので \(P\le u\)。
\(Q_C\) のBetti数は \((1,1)\) だから、(4.8) が三つの上界を与える。
\(n\ge1\) のとき \(y^n\) の点の第一座標は \(n-\lceil na/u\rceil\le n-1\) であり、(4.7) の第二の上界から (5.2) の前半が出る。
\(n\ge3\) なら \(\lfloor(n-2)/2\rfloor\le n-3\) なので、後半は \(\sum_{n=3}^{u-1}(n-3)=\binom{u-3}2\) から従う。

補題 2.3 により、\(F_i^{\min}(u)\) と比べればよい。第一行は
\[
\binom u2+1-\Bigl(u+\binom{u-3}2+1\Bigr)=2u-6\ge0.
\]
第二行は \(\binom{u-3}2\le\binom u3\) から \(u+2\binom{u-3}2\le u+2\binom u3\)。
第三行は、\(u=3,4\) なら (5.2) により \(R=0\)、\(u\ge5\) なら \(\binom{u-3}2\le\binom u2\le F_3^{\min}(u)\)。□

[LTV] の定理を引用せずに済むので、生成元が3個の場合も第3章と第4章だけで閉じる。
ただし [LTV] はより強い評価も与えており、上の議論がそれを再現するわけではない。

