from e4_core import *
import sys
for u in range(5,int(sys.argv[1])+1):
  mz=0;mn=99;notd1=0
  for a in range(1,u):
    for b in range(a+1,u):
      if gcd(gcd(a,b),u)>1: continue
      M,ell=stairs(u,a,b);W=1+sum(ell);P=sum(map(len,M))
      best=(-1,)
      for d in (1,2,3):
        for m in range(d*u+2,d*u+2+3*u):
          if gcd(m,d)>1: continue
          Z=sum(len(x)-1 for x in T(u,M,m,d))
          if Z>best[0]: best=(Z,d,m)
      mz=max(mz,best[0]); mn=min(mn,W-P-best[0])
      if best[1]!=1 or best[2]>2*u+1: notd1+=1
  print(u,"max sum z",mz,"min (W-P-maxZ)",mn,"argmax outside d=1,m<2u+2:",notd1)
