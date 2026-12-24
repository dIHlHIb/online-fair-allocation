"""Evaluate a rational upper bound on every new subset weight."""
from fractions import Fraction as F
from itertools import combinations, product
from allocate import allocate, rule

def check():
    # d=3. Coordinates and full bids in thirds. Tiny bids in units 1/(3R).
    data=[]
    d,L=3,16
    for n in (2,3,4):
        R=1<<(9*n)
        for profile in range(6):
            X=[[3*(n-i)*L for i in range(n)],[0]*n,[3*n*L]*n,
               [3*n*L]+[1]*(n-1),[3*(n-i)*L+(-1)**i for i in range(n)],
               [3*n*L-5]+[3*(n-1)*L+4]*(n-1)][profile]
            menu=[0,1,3*(n+1),3*R]
            for bid in product(menu,repeat=n):
                x=[F(y,3) for y in X]
                ts=[F(u,3*R) for u in bid]
                i=rule(x,ts,d,R,L)
                P=Q=old=new=F()
                for k in range(n+1):
                    for A in combinations(range(n),k):
                        exponent=sum(X[j] for j in A)-3*L*sum(range(n-k+1,n+1))
                        p=q=F(2)**exponent
                        for j in A:
                            if j==i:q*=F(2)**(-min(X[j],bid[j]))
                            elif bid[j]<=R:q*=1+F(bid[j],R) # convex upper bound
                            else:q*=8
                        P+=p
                        Q+=q
                        if A==tuple(range(k)):
                            old+=p
                            new+=q
                assert Q<=(1+2**(n+3)*F(8)**(n-L//2))*P
                data.append([X,bid,i,str(P),str(Q),str(new-old)])
    history=[]
    for n in (2,3,4):
        goods=[[((j+s)%5)*2**((s*j+s)%13) for j in range(n)] for s in range(40)]
        goods[0]=[0]*n
        history.append([goods,list(allocate(n,goods))])
    return data,history
