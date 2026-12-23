"""端点模型 (第4章) の数値データ：階段 M_r、競合 T_s、R、P_G、Σz_s、H_x を直接計算する。"""
from math import gcd,comb
from itertools import combinations
def core(offs,u,nmax=None):
    """minimal points per residue: returns list Min[r]=[(L,K)]"""
    nmax=nmax or u
    S=[{0}]
    B=[0]+list(offs)+[u]
    for n in range(nmax+1): S.append({x+b for x in S[-1] for b in B})
    pts=[set() for _ in range(u)]
    for n,s in enumerate(S):
        for x in s:
            r=x%u;K=x//u;L=n-K-(r>0); pts[r].add((L,K))
    Min=[]
    for r in range(u):
        P=sorted(pts[r]); m=[];b=10**9
        for L,K in P:
            if K<b: m.append((L,K));b=K
        Min.append(m)
    return Min
def inM(m,p): return any(p[0]>=a and p[1]>=b for a,b in m)
def staircase(P):
    m=[];b=10**9
    for L,K in sorted(P):
        if K<b: m.append((L,K));b=K
    return m
def data(m,d,offs,u):
    Min=core(offs,u); eps=lambda r:int(r>0)
    Ts=[]
    Hx=max(L for M in Min for L,K in M)
    for s in range(u):
        st=[]
        for j in range(1,Hx//2+u+3):
            r=(s-j*m)%u; c=(r+j*m-s)//u
            for L,K in Min[r]: st.append((max(0,L-j*d-c+eps(r)-eps(s)),K+c))
        Ts.append(staircase(st))
    R=0;PG=0
    for s in range(u):
        M,T=Min[s],Ts[s]
        for p in M: PG+= not inM(T,p)
        La=max(a for a,b in T+M)+1;Ka=max(b for a,b in T+M)+1
        dead=lambda p:inM(T,p)
        for L in range(La+1):
            for K in range(Ka+1):
                p=(L,K)
                if inM(M,p) and not dead(p) and dead((L+1,K)) and dead((L,K+1)): R+=1
    z=sum(len(T)-1 for T in Ts)
    return Min,Ts,R,PG,z,Hx
