from e4_core import *
import sys
bad=[];ex={};n=0
for u in range(3,int(sys.argv[1])+1):
  best=0;mn=99
  for a in range(1,u):
    for b in range(a+1,u):
      if gcd(gcd(a,b),u)>1: continue
      n+=1
      M,ell=stairs(u,a,b);W=1+sum(ell);P=sum(map(len,M))
      S=sum(max(0,(p[0]-1)//2) for x in M for p in x)
      Mx=max(len(x) for x in M)
      best=max(best,S)
      if S:mn=min(mn,W-P-S)
      if P+S>W: bad.append((u,a,b,P,S,W))
  print(u,"maxS",best,(u-4)**2//4,"min slack S>0",mn)
print(n,len(bad),bad[:40])
