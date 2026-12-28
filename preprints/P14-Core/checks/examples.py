"""Run from the distribution root with python -B -m checks.examples."""
from itertools import combinations
from witness import candidates, solve
from checks.koszul import atoms, ranks


def verify(s,t,x):
    assert (atoms(s),atoms(t))==(s,t)
    for local in [False,True]:
        a,b = ranks(s,local),ranks(t,local)
        assert [w-(a[i] if i<len(a) else 0) for i,w in enumerate(b) if 1<=i<len(t)-1] == list(x)


if __name__=='__main__':
    count = 0
    for v in range(2,9):
        for both in [True,False]:
            for x,m,removed in candidates(v,both):
                s = tuple(m+j for j in range(v+1) if j not in removed)
                verify(s,tuple(range(m,m+v+1)),x)
                count += 1
    print('Direct check of all',count,'listed constructions for 2 <= v <= 8, both rings over F_2.')
    for v,bounds in [(9,[('y1',9),('y3',183),('y4',335),('y9',6)]),
                     (10,[('x1',10),('x2',73),('x4',391),('x9',7)])]:
        assert len(solve(v,True,bounds)['conflict']) == 4
        for sub in combinations(bounds,3):
            ans = solve(v,True,sub)
            assert all(ans['gaps'][k]<=a for k,a in sub)
            verify(ans['source'],ans['target'],[ans['gaps'][f'x{i}'] for i in range(1,v)])
        print('Verified every triple for v =',v,'on directly constructed rings over F_2.')
