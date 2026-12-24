"""Integer Gram-Schmidt followed by elimination of independently scaled columns."""
from math import gcd
from fractions import Fraction as Q
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def build(m,b):
    n=m+b
    L=[[4*int(i==j)-4*int(i>j) for j in range(n)] for i in range(n)]
    for u in range(b):L[m+u][u if u<m else m//2]+=7
    return L
def qr(L):
    cols=[]
    for v in zip(*L):
        for w in cols:
            a,b=dot(w,w),dot(w,v)
            if b:
                v=[a*x-b*y for x,y in zip(v,w)]
                d=gcd(*v)
                v=[x//d for x in v]
        cols.append(v)
    return cols
def trial(m,b):
    n=m+b
    L=build(m,b)
    cols=qr(L)
    norms=[dot(v,v) for v in cols]
    scores=[Q(max(map(abs,v))**2,t) for v,t in zip(cols,norms)]
    M=max(scores)
    mat=[[4*x for x in row] for row in zip(*cols)]
    # Eliminate diagonally, verifying each partial pivot is valid, in integers.
    peak=M
    for j in range(n-1):
        assert mat[j][j]>0
        for i in range(j+1,n):
            assert mat[i][j]*4==L[i][j]*mat[j][j] and abs(L[i][j])<=4
            for k in range(j,n):
                v=4*mat[i][k]-L[i][j]*mat[j][k]
                assert v%4==0
                mat[i][k]=v//4
        for k in range(j+1,n):
            vmax=max(abs(mat[i][k]) for i in range(j+1,n))
            peak=max(peak,Q(vmax*vmax,16*norms[k]))
    raw=Q(mat[-1][-1]**2,16*norms[-1])
    ratio=raw/M/4**(n-1)
    assert ratio<=(Q(2,3)+Q(4,3*4**(n-1)))**2
    assert peak==raw
    return n,[list(v) for v in cols],M,raw
