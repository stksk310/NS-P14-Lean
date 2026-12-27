"""Threshold and nearest point decoders from B(1), B(2). Asymptotic, not a finite certificate.
Outputs the minimizing omission counts, residue fractions and squared distances.
Requires L >= 4 and positive scores. Rational readings, e.g. 121/2, are allowed.
"""
from fractions import Fraction as F
from argparse import ArgumentParser

def scale(L,z):
    # T_{L+1}(z) for z a positive integer.
    return ((L*z-1)*(1+z)**L+1+z)//z

def project(x,y):
    points=[(F(1),F(1),F(0)),(F(1,2),F(1,2),F(1,2)),
            (F(2,3),F(1,3),F(2,3)),(F(1),F(1),F(1))]
    for (a,b,c),(d,e,f) in zip(points,points[1:]):
        u,v=d-a,e-b
        r=max(0,min(1,((x-a)*u+(y-b)*v)/(u*u+v*v)))
        yield (x-a-r*u)**2+(y-b-r*v)**2, (c+r*(f-c))%1

def threshold(L,b1,b2):
    """Exact arithmetic for the asymptotic 1/11 rule at z=1,2."""
    x,y=F(b1)/scale(L,1),F(b2)/scale(L,2)
    if L<4 or min(x,y)<=0:
        raise ValueError('Require L >= 4 and positive values.')
    for j in range(L):
        if 11*(x+y)>10:
            return j
        x*=2
        y*=3
    return None

def nearest(L,b1,b2):
    x,y=F(b1)/scale(L,1),F(b2)/scale(L,2)
    if L<4 or min(x,y)<=0:
        raise ValueError('Require L >= 4 and positive values.')
    best=None
    answers=set()
    for t in range(L):
        if x>=1 and y>=1 and best is not None and (x-1)**2+(y-1)**2>best:
            break
        for d,r in project(x,y):
            if best is None or d<best:
                best=d
                answers=set()
            if d==best:
                answers.add((t,r))
        x*=2
        y*=3
    return best,sorted(answers)

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('L',type=int)
    p.add_argument('at_one',type=F)
    p.add_argument('at_two',type=F)
    args=p.parse_args()
    print('Threshold estimate of omissions',threshold(args.L,args.at_one,args.at_two))
    dist,winners=nearest(args.L,args.at_one,args.at_two)
    print('Asymptotic estimate. Squared distance',float(dist))
    for t,y in winners:
        print('omissions',t,'residue fraction modulo 1',float(y))
