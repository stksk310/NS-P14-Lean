"""Greatest ranks in the Cohen--Macaulay extension class in Section 15.
Arguments p t r are the codimension, number of lost letters and
codimension of the support of B/A. Feasibility includes nonreduced rings.
"""
from argparse import ArgumentParser
from math import comb, isqrt

def C(a,b):
    return 0 if b<0 or b>a else comb(a,b)

def theta(n,i):
    # Closed form for the alternating prefix of T_n.
    return i*C(n-1,i+1)+C(n-2,i)

def adjacent(c):
    return [x+y for x,y in zip([0]+c,c+[0])]

def bound(p,t,r):
    if min(p,t,r)<1 or t*r>comb(p+1,2):
        raise ValueError('Require p,t,r positive and t*r <= p*(p+1)/2.')
    v=p+t+1
    m=[t*r]
    while m[-1]:
        q=m[-1]
        l=(isqrt(8*q-1)+1)//2
        assert C(l,2)<q<=C(l+1,2)
        m.append(q-l)
    second=t*comb(r,2)+sum(m[1:])
    budget=t*p+comb(t+1,2)
    ranks=[1]
    for i in range(1,max(p+r,v-1)):
        a=sum(w*C(p-1-j,i-1) for j,w in enumerate(m[1:-1],1))
        b=t*sum(comb(r,l+1)*C(p-1,i-l) for l in range(1,min(i+1,r)))
        ranks.append(theta(p+1,i)+a+b)
    target=[theta(v,i) for i in range(len(ranks))]
    return dict(V=v,dimensions=m,first_cost=second,budget=budget,
                tail_ok=r<=t+1,first_ok=second<=budget,ranks=ranks,target=target)

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    for x in ('p','t','r'):
        ap.add_argument(x,type=int)
    args=ap.parse_args()
    try:
        result=bound(args.p,args.t,args.r)
    except ValueError as err:
        ap.error(str(err))
    for k,x in result.items():
        print(k,x)
    print('Universal comparison',result['tail_ok'] and result['first_ok'])
    print('Extremal Betti numbers, padded',adjacent(result['ranks']))
    print('Target Betti numbers, padded',adjacent(result['target']))
