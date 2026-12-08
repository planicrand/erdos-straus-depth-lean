from math import comb, log
from fractions import Fraction
from sympy import factorint, totient, divisors

N = 2000
D = 5**17+1

def tau(k, n):
    return 0 if n == 0 else __import__('math').prod(comb(e+k-1,k-1) for e in factorint(n).values())

def weight(n):
    return Fraction(21,10)**len(factorint(n)) * Fraction(n, int(totient(n)))

for e in range(1001):
    assert comb(e+2,2)**2 <= comb(e+8,8)
for n in range(1,N+1):
    assert tau(3,n)**2 <= tau(9,n)
    assert weight(n)**2 <= 5**17*tau(5,n)
for R in range(3,N+1,4):
    n=(R+1)//4
    ds=divisors(n)
    pairs=[(a,t) for a in ds for t in divisors(n//a)]
    assert len(pairs)==tau(3,n)
    W={(-a*pow(t,-1,R))%R for a,t in pairs}
    assert len(W)<=tau(3,n)
for B in [2,3,10,30,100,300,1000,2000]:
    L=1+log(B)
    for k in (5,9):
        assert sum(tau(k,n)/n for n in range(1,B+1)) <= L**k
    density=sum(float(weight(R))*tau(3,(R+1)//4)/R for R in range(3,B+1,4))
    assert density <= D*L**7
print('PASS: 1001 binomial cases; 2000 tau and 2000 weight cases; 500 witness moduli; 8 harmonic/density cutoffs.')
print('This checks arithmetic examples only, not Lean proof terms.')
