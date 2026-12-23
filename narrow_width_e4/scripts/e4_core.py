from math import gcd
import sys
from collections import Counter
def stairs(u,a,b):
    pts=[set() for _ in range(u)]; ell=[None]*u
    for s in range(u):
        for t in range(u-s):
            B=s*a+t*b;r=B%u;K=B//u;n=s+t
            pts[r].add((n-K-(r>0),K,s,t))
            if ell[r] is None or n<ell[r]: ell[r]=n
    M=[]
    for r in range(u):
        P=sorted(pts[r]);out=[];mk=10**9
        for p in P:
            if p[1]<mk: out.append(p);mk=p[1]
        M.append(out)
    return M,ell
def T(u,M,m,d):
    Hx=max(p[0] for x in M for p in x)
    g=[set() for _ in range(u)]
    for r in range(u):
        for j in range(1,Hx+3):
            v=r+j*m;s=v%u;c=v//u
            for p in M[r]:
                g[s].add((max(0,p[0]-j*d-c+(r>0)-(s>0)),p[1]+c))
    res=[]
    for s in range(u):
        mk=10**9;o=[]
        for p in sorted(g[s]):
            if p[1]<mk:o.append(p);mk=p[1]
        res.append(o)
    return res
if __name__=="__main__":
    U=int(sys.argv[1]);cnt=0;viol=0;bad=0;shown=0;slack=Counter();tight=[]
    for u in range(3,U+1):
      for a in range(1,u):
        for b in range(a+1,u):
          if gcd(gcd(a,b),u)>1: continue
          M,ell=stairs(u,a,b);W=1+sum(ell);P=sum(map(len,M))
          for d in range(1,4):
            for m in range(d*u+2,d*u+2+3*u):
              if gcd(m,d)>1: continue
              t=T(u,M,m,d);Z=sum(len(x)-1 for x in t);cnt+=1
              if P+Z>W: bad+=1;print("BAD",u,a,b,d,m)
              slack[W-P-Z]+=1
              if Z and W-P-Z==0: tight.append((u,a,b,d,m,P,Z,W))
              v=[r for r in range(u) if len(M[r])-1+len(t[(r+m)%u])-1>ell[r]-(r>0)]
              if v:
                viol+=1
                if shown<12: shown+=1;print("local viol",u,a,b,d,m,[(r,ell[r],[q for q in M[r]],t[(r+m)%u]) for r in v],"slack",W-P-Z)
    print(cnt,"bad",bad,"localviol",viol);print(sorted(slack.items())[:8]);print(len(tight),tight[:30])
