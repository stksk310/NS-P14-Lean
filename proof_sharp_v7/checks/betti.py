"""半群環の接錐の Betti 数を、有限体上の Koszul 複体の階数から直接計算する（本文とは独立）。"""
from itertools import combinations
from math import gcd,comb
from functools import reduce
def mingens(g):
    g=sorted(set(g));out=[]
    M=max(g);ok=[True]+[False]*M
    for x in g:
        if not ok[x]: out.append(x)
        ok=[True]+[False]*M
        for n in range(1,M+1): ok[n]=any(n>=y and ok[n-y] for y in out)
    return out
def rank(rows,p):
    piv={};r=0
    for row in rows:
        row={c:v%p for c,v in row.items() if v%p}
        while row:
            c=min(row)
            if c in piv:
                f=row[c];q=piv[c]
                for k,v in q.items():
                    nv=(row.get(k,0)-f*v)%p
                    if nv: row[k]=nv
                    else: row.pop(k,None)
            else:
                inv=pow(row[c],-1,p);piv[c]={k:v*inv%p for k,v in row.items()};r+=1;break
    return r
def betti(g,p=2,N=None):
    g=mingens(g);m=g[0];e=len(g)
    N=N or (m*g[-1]+sum(g))
    INF=-1;o=[0]+[INF]*N
    for n in range(1,N+1):
        b=max((o[n-y] for y in g if n>=y),default=-1)
        o[n]=b+1 if b>=0 else -1
    subs=[list(combinations(range(e),i)) for i in range(e+2)]
    tot=[0]*(e+1)
    for n in range(N+1):
        lay=[{} for _ in range(e+2)]
        for i in range(e+1):
            for J in subs[i]:
                w=n-sum(g[j] for j in J)
                if w>=0 and o[w]>=0: lay[i].setdefault(o[w]+i,[]).append(J)
        degs=set().union(*[set(l) for l in lay])
        for D in degs:
            rk=[0]*(e+2)
            for i in range(1,e+1):
                rows=[]
                for J in lay[i].get(D,[]):
                    row={}
                    for t,j in enumerate(J):
                        K=J[:t]+J[t+1:];w=n-sum(g[x] for x in K)
                        if o[w]+i-1==D: row[K]=(-1)**t
                    if row: rows.append(row)
                rk[i]=rank(rows,p)
            for i in range(e+1): tot[i]+=len(lay[i].get(D,[]))-rk[i]-rk[i+1]
    return tot
def comp(g): g=mingens(g);return mingens(range(g[0],g[-1]+1))
def formula(m,v):
    D=v-((m-1)%v);r=[1]
    for i in range(1,v+1): r.append(i*comb(v,i+1)+((D+1-i)*comb(v,i-1) if i<=D else (i-D)*comb(v,i)))
    return r
