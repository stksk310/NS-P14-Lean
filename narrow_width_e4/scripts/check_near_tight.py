from e4_core import *
import sys
for u in range(int(sys.argv[1]),int(sys.argv[2])+1):
  for a in range(1,u):
    for b in range(a+1,u):
      if gcd(gcd(a,b),u)>1: continue
      M,ell=stairs(u,a,b);W=1+sum(ell);P=sum(map(len,M))
      S=sum(max(0,(p[0]-1)//2) for x in M for p in x)
      best=(-1,);
      for d in (1,2,3):
        for m in range(d*u+2,d*u+2+3*u):
          if gcd(m,d)>1: continue
          Z=sum(len(x)-1 for x in T(u,M,m,d))
          if Z>best[0]: best=(Z,d,m)
      if S>W-P or best[0]>=W-P-1: print(u,a,b,"W-P",W-P,"S",S,"maxZ",best)
