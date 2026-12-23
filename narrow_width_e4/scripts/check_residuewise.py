from e4_core import *
import sys
C=Counter();ex={};tot=0;mslack=Counter()
mz={}
for u in range(3,int(sys.argv[1])+1):
  for a in range(1,u):
    for b in range(a+1,u):
      if gcd(gcd(a,b),u)>1: continue
      M,ell=stairs(u,a,b)
      for d in (1,2):
        for m in range(d*u+2,d*u+2+2*u):
          if gcd(m,d)>1: continue
          t=T(u,M,m,d)
          tot+=1
          for r in range(u):
            z=len(t[(r+m)%u])-1;p=len(M[r])-1;e=ell[r]-(r>0)
            mz[(p,ell[r])]=max(mz.get((p,ell[r]),0),z)
            if p+z>e:
              C[(p,z,ell[r])]+=1; ex.setdefault((p,z,ell[r]),(u,a,b,d,m,r,M[r],t[(r+m)%u]))
print(tot);
for k in sorted(C): print(k,C[k],ex[k])
print(sorted(mz.items()))
