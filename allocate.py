"""Public-information deterministic allocation."""
from fractions import Fraction as F

def parameters(n,s):
    d=3
    while True:
        R=1<<(3*n*d)
        if d*(R//2-n)>=n+6+(s*(s+1)-1).bit_length():
            return d,R
        d+=1

def rule(scores,bids,d,R,L):
    n=len(scores)
    order=sorted(range(n),key=lambda i:-scores[i])
    ex=[]
    a=F()
    for j,i in enumerate(order):
        a+=scores[i]-(n-j)*L
        ex.append(int((a*d)//1))
    for j in range(n-2,-1,-1):ex[j]=max(ex[j],ex[j+1])
    # Compare dyadically weighted fractions without a large shift.
    def le(u,a,v,b):
        if not u:return True
        if not v:return False
        l=u.numerator*v.denominator
        r=v.numerator*u.denominator
        delta=l.bit_length()+a-r.bit_length()-b
        if delta:return delta<0
        return l<<max(0,a-b)<=r<<max(0,b-a)
    best=None
    for j,i in enumerate(order):
        if R*bids[i]>=n+1:
            if best is None or le(4*n*n*d*bids[order[best]],ex[best],F(1),ex[j]):
                return i
            break
        if best is None or not le(bids[i],ex[j],bids[order[best]],ex[best]):best=j
    return order[best]

def allocate(n,stream):
    """Yield zero-based winners for nonnegative integers or Fractions."""
    if type(n) is not int or n < 2:
        raise ValueError("At least two agents are needed")
    H=[F(0)]*n
    V=H.copy()
    B=H.copy()
    for s,item in enumerate(stream,1):
        item=tuple(item)
        if len(item)!=n or any(type(u) not in (int,F) or u<0 for u in item):
            raise ValueError("Supply n nonnegative integers or Fractions")
        d,R=parameters(n,s)
        H=list(map(max,H,item))
        x=[max(F(0),v-(R+1)*a)/h if h else F(0) for v,a,h in zip(V,B,H)]
        t=[F(v,h) if h else F(0) for v,h in zip(item,H)]
        i=rule(x,t,d,R,R)
        V=[v+a for v,a in zip(V,item)]
        B[i]+=item[i]
        yield i
