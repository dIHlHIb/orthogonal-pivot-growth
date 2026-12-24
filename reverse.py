"""Exact reverse construction from the rows of the inverse. No forward QR or elimination."""
from fractions import Fraction as F
from math import gcd
def gamma(i,j):
    if i<j:return 0
    return 1 if i==j else 2**(i-j-1)
def row(n,i):
    # Four times row i of inverse by the cross-block convolution formula.
    m=n//2
    if i<m:return [4*gamma(i,j) for j in range(n)]
    U=[4*gamma(i,j) for j in range(m,n)]
    w=[]
    for k in range(m):
        t=4*2**(i-m)-7*gamma(i-m,k)
        if n%2 and i==n-1 and k==m//2:t-=7
        w.append(t)
    return [sum(w[k]*gamma(k,j) for k in range(j,m)) for j in range(m)]+U
def audit(n,C,max2,piv2):
    invert=[]
    M=F()
    for i in reversed(range(n)):
        v=row(n,i)
        if i==n-1:
            raw=F(sum(t*t for t in v),16)
            assert raw==F(piv2)
        for d,u in invert:
            c=sum(x*y for x,y in zip(u,v))
            g=gcd(c,d)
            c,d=c//g,d//g
            v=[d*a-c*b for a,b in zip(v,u)]
            h=gcd(*v)
            v=[x//h for x in v]
        h=gcd(*v)
        v=[x//h for x in v]
        scale=gcd(*C[i])
        assert v==[x//scale for x in C[i]]
        length=sum(x*x for x in v)
        invert.append((length,v))
        M=max(M,F(max(x*x for x in v),length))
    assert M==F(max2)
    assert F(1,3)<raw/M/4**(n-1)<F(4,9)
    return raw/M/4**(n-1)
