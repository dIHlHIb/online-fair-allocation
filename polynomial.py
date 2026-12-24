"""Second implementation. Use polynomial coefficients and exact rational comparisons."""
from fractions import Fraction as Q

def choose(X,A):
    # Sorted grid only. Compare all head bids by full integer weights.
    n=len(X)
    offset=48*n*(n+1)//2
    p=[1<<(offset+sum(X[:k])-48*k*(2*n+1-k)//2) for k in range(1,n+1)]
    w=[max(p[j:]) for j in range(n)]
    h=next((j for j,u in enumerate(A) if u>=3*(n+1)),n)
    if h==0:return 0
    i=max(range(h),key=lambda j:A[j]*w[j])
    if h<n and 4*n*n*A[i]*w[i]<=(1<<(9*n))*w[h]:return h
    return i

def poly(values):
    n=len(values)
    coeff=[Q(1)]+[Q(0)]*n
    pref=Q(0)
    prod=Q(1)
    for j,v in enumerate(values):
        for k in range(j+1,0,-1):coeff[k]+=v*coeff[k-1]
        prod*=v
        pref+=prod/(1<<(24*(j+1)*(2*n-j)))
    return sum(c/(1<<(24*k*(2*n+1-k))) for k,c in enumerate(coeff)),pref

def audit(data,histories):
    for X,A,i,P,Qnew,diff in data:
        n=len(X)
        assert choose(X,A)==i
        base=8**(3*n)
        old=[Q(1<<v) for v in X]
        fresh=[v*(8 if a==3*base else Q(base+a,base)) for a,v in zip(A,old)]
        fresh[i]=Q(1<<max(0,X[i]-A[i]))
        p,f=poly(old)
        q,g=poly(fresh)
        assert p==Q(P) and q==Q(Qnew) and g-f==Q(diff)
        assert (q-p)*(8**(8-n))<=p*(2**(n+3))
        # Prefix-only test on the counterfactual untruncated step. Cap the
        # discount at X_i+3(n+1) if necessary, retaining an upper bound.
        fresh[i]=Q(2)**max(-3*(n+1),X[i]-A[i])
        assert poly(fresh)[1]<=f
    for stream,winners in histories:
        n=len(stream[0])
        R=8**(3*n)
        for s,I in enumerate(winners):
            assert 8*(s+1)*(s+2)*2**(n+3)<=(1<<min(512,3*(R//2-n)))
            for j in range(n):
                v=[g[j] for g in stream[:s+1]]
                B=sum(a for a,k in zip(v,winners) if j==k)
                U=max([0]+[a for a,k in zip(v,winners) if j!=k])
                assert sum(v)<=((n+1)*R+1)*(B+U)
                # Check actual renormalization, including a rising maximum.
                if max(v):
                    prior=sum(v[:-1])-(R+1)*(B-(I==j)*v[-1])
                    change=v[-1]*(-R if I==j else 1)
                    assert max(0,sum(v)-(R+1)*B)<=max(0,max(0,prior)+change)
                    if max(v[:-1],default=0):
                        assert Q(max(0,prior),max(v))<=Q(max(0,prior),max(v[:-1]))
    print('independent subset polynomials and clipped updates passed',len(data))
