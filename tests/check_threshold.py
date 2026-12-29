"""Exact finite illustrations of the analytic threshold, including GF(8), GF(16).
No finite search is used in the proof.
"""
import sympy as s
from collections import Counter
from itertools import product

def gf_mul(x,y,poly,q):
    z=0
    while y:
        if y&1:z^=x
        x<<=1
        if x&q:x^=poly
        y>>=1
    return z

def parts(q,poly=None):
    pts=list(product(range(q),repeat=2))
    if poly is None:
        L=[[(y-m*x)%q for x,y in pts] for m in range(q)]
    else:
        L=[[(y^gf_mul(m,x,poly,q)) for x,y in pts] for m in range(q)]
    L.append([x for x,y in pts])
    assert all(Counter(r)==Counter({j:q for j in range(q)}) for r in L)
    assert all(len(set(zip(L[i],L[j])))==q*q for i in range(q+1) for j in range(i))
    assert all(sum(r[0]==r[j] for r in L)==1 for j in range(1,q*q))
    return L

def check(q,a,poly=None):
    L=parts(q,poly)
    A=sum(a); b=q-2*A
    assert b>=0
    # At the all-minus-one phase, S-1 exactly equals the global minimum.
    S=1+b-2*A
    C=1-S
    diag=s.Rational((1+(q-1)*S)**2,q**4)
    ref=s.Rational((1-S+q)**2,q**4)
    witness=diag+(q-1)*ref-s.Rational(1,q)
    assert witness==s.Rational(q-1,q**3)*C*C
    counts=[b+1]+[k for k in a for _ in (1,-1)]
    assert sum(counts)==len(L)
    minF=q-4*A
    status='exact' if minF<0 else ('approximate-only for independent rank>=2' if minF==0 else 'no-approximate')
    print(q,q*q,a,'minF',minF,'witness at min',witness,status)

if __name__=='__main__':
    check(5,[1,1])
    check(7,[1,1,1])
    check(8,[1,1],0b1011)
    check(8,[2,1],0b1011)
    check(16,[1,1],0b10011)
    check(16,[1,3],0b10011)
    x,y,q=s.symbols('x y q',real=True)
    C2=x*x+y*y
    diff=s.expand((q-(q-1)*x)**2+(q-1)**2*y*y+(q-1)*((q+x)**2+y*y)-q**3-q*(q-1)*C2)
    assert diff==0
    print('ALL EXACT THRESHOLD AND WITNESS CHECKS PASSED')
