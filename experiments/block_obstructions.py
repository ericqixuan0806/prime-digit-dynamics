"""Integer checks for T28–T31 and the shifted-height bound. Python standard library."""
from collections import Counter
from math import gcd, prod
import json

from centered_cuts import decimal_order
from two_block_descents import complete_words
from verify import CYCLE, check, require


def shifted_bound(t, n, e, u, f, y):
    """The input is one actual terminal block. No hypothesis on an infinite orbit."""
    V = 10**n
    w = y % 10
    require(0 < n <= t and u > V and f > 0 and y > 5, ('terminal', t,n,u,f,y))
    require((10**t+e)%u == 0 and (9*u*y+f)%V == 0, 'actual end')
    nu = decimal_order(9*y+w-10)
    D = 10**max(n-nu,0)
    m, rem = divmod(D*((10-w)*u+f), V)
    require(rem == 0 and 0 < m*V <= 10*D*u, 'shifted multiple')
    k = (2*t+n)//(2*n)
    require(2*abs(t-k*n)<=n, 'nearest')
    bound = 10**max(0,t-k*n)*(D*f)**k + 10**max(0,k*n-t)*e*m**k
    require(bound % u == 0 and bound >= u, 'positive remainder')
    require(V**(2*k+1)<(1+e)**2*(10*D*u)**(2*k), 'shifted bound')
    if e == 1 and t > n and 2*n > t:
        require(nu <= t-n, ('unit gap',t,n,e,u,f,y))
    return k,nu


def real_words(rows):
    counts, signs, examples = Counter(), Counter(), {}
    for z,y,blocks in complete_words(rows):
        s,_,a = blocks[0]
        n,x,c = blocks[-1]
        t = sum(length for length,_,_ in blocks)
        e = prod(u for _,_,u in blocks)-10**t
        digit, last = z%10, y%10
        k,nu = shifted_bound(t,n,e,c,x%10,y)
        counts['first_descents'] += 1
        counts['height_order_at_least_n'] += (nu >= n)
        counts['nearest_exponent_max'] = max(k,counts['nearest_exponent_max'])
        if len(blocks) != 3:
            continue
        counts['exactly_three'] += 1
        ell,middle,b = blocks[1]
        f = middle%10
        require(a*f >= digit+10 and (a*f-digit)%10 == 0, 'first digit carry')
        P,U,V,W = 10**s,10**ell,10**n,10**t
        # Two finite choices of intercept, one on each side of the endpoint.
        # Their denominators are allowed to vary. They are not infinite-orbit limits.
        for beta in (-last,10-last):
            D = 10**max(0,t-decimal_order(9*y-beta))
            gamma = D*e*beta
            L = (9*D*e*y-gamma)//W-D*(9*(z-y)+digit)
            K = e*L-gamma
            H = D*(x%10)
            R = L*P-D*a*f+D*digit
            B = L*c-H*(V-1)
            require((K*P+D*digit*e)%a == 0, ('first divisor',z))
            require(H*a*b*(V-1) == R*U*V+D*a*f*V+gamma, ('terminal identity',z))
            require(a*b*B == D*((a*f-digit)*U-a*f)*V+K, ('second cut',z))
            m,rem = divmod(gamma*c+e*H,V)
            gap = H*P*(V-1)-R*c
            require(rem == 0 and U*gap == D*a*f*c-e*H+m, ('signed gap',z))
            if e<=7:
                require(gap != 0, ('small excess nonvanishing',z))
            signs['zero' if gap==0 else 'positive' if gap>0 else 'negative'] += 1
            if gap<0 and ('negative' not in examples or z<examples['negative']['seed']):
                examples['negative'] = dict(seed=z, end=y, cofactors=[a,b,c], e=e,
                                            gamma=gamma, D=D, gap=gap)
        if e<=7:
            examples[str(z)] = dict(lengths=[s,ell,n], cofactors=[a,b,c], e=e, end=y)
    require(counts['first_descents']==102245 and counts['exactly_three']==2711, 'coverage')
    return dict(counts=dict(counts), signed_gaps=dict(signs), examples=examples)


def approximate_pair(t,x,T):
    # Select the closest approximation from the allowed denominators.
    err,j,i=min((abs(j*x-i*t),j,i) for j in range(1,T+1)
                for i in ((j*x)//t,(j*x)//t+1) if i<=j)
    g=gcd(i,j)
    require(err*T <= t, 'pigeonhole')
    return i//g,j//g


def binomial_tests():
    """Include positive and negative constants, shifts and exact cancellation."""
    T=12
    cases = ((1,1),(1,-1),(3,7),(7,-3),(1,10),(10,1),(10,-1),(1,-10))
    totals=Counter()
    exact_examples={}
    for t in range(2,181):
        W=10**t
        for x in range(1,t):
            i,j=approximate_pair(t,x,T)
            b=j*x-i*t
            for p,q in cases:
                if p*10**x+q==0:
                    continue
                for e in (1,3,7,9,11,13):
                    A=gcd(p*10**x+q,W+e)
                    remainder=(-q)**j*10**max(0,-b)-p**j*(-e)**i*10**max(0,b)
                    cap=2*max(10,abs(q),abs(p)*e)**T*10**((t+T-1)//T)
                    require(remainder%A==0 and abs(remainder)<=cap,'integer elimination')
                    totals['pairs']+=1
                    if A>cap:
                        require(remainder==0, 'forced zero')
                        totals['above_cap']+=1
                    if remainder or not 0<i<j:
                        continue
                    require(e==1 and j%2==1 and t%j==0, 'classification')
                    tau=t//j
                    shift=x-i*tau
                    require(q*10**max(0,-shift)==p*(-1)**(i+1)*10**max(0,shift), 'sign')
                    require((abs(p)*10**max(0,shift)*(10**tau+1))%A==0,'common factor')
                    totals['interior_zeros']+=1
                    if A>cap:
                        totals['above_cap_interior']+=1
                        exact_examples.setdefault('plus' if q>0 else 'minus',
                                                  dict(p=p,q=q,t=t,x=x,i=i,j=j,A=A))
    for Y in (10,100,1000,10**30):
        for j in range(1,80,2):
            require((Y**j+1-j*(Y+1))%(Y+1)**2==0,'multiplicity')
            totals['multiplicity_tests']+=1
    return dict(T=T, max_t=180, coefficients=cases, counts=dict(totals), examples=exact_examples)


def exceptional_tests():
    """Test the pure algebra of T29.  The choices here are not prime orbits."""
    tests=0
    for tau in range(1,21):
        X=10**tau
        for ell in range(1,tau+1):
            U=10**ell
            for Y in sorted(set([1,X+1,gcd(11,X+1)])):
                for d in (3,9):
                    for f in (1,3,7,9):
                        p,q=f*(U-1),d*U*Y
                        b=gcd(p*X-q,X**3+1)
                        require((q**3+p**3)%b==0 and q**3+p**3>0,'cubic')
                        tests+=1
    return tests


def long_block_checks():
    """T31. Necessary digit tests when just one of the three lengths grows."""
    checks={}
    for e in (9,11,13):
        totals=Counter()
        for w in (1,3,7,9):
            d=e*w%10
            if d in (3,9):
                # h=2 gives the base case. Multiplying by ten outstrips the linear term.
                require(e*(10*w+81*2)<=10*d*100, 'first long')
                totals['first']+=1
            # Failure requires a*f*10<18*e, so a < 18*e/30.
            for f in (3,9):
                for a in range(3,18*e//30+1):
                    if gcd(a,10*e*d)>1 or a*f%10!=d:
                        continue
                    require(e*(w+9)<=a*f*10,'middle long')
                    totals['middle']+=1
            # Last long requires a*b<=3*e. Modulo 3 the product is 1+e.
            for a in range(3,e+1):
                for b in range(3,3*e//a+1):
                    if gcd(10*e,a*b)>1 or ((1+e)%3 and a*b%3==0):
                        continue
                    for v in (3,9):
                        f=b*v%10
                        if a*f%10!=d:
                            continue
                        totals['last_before_coprimality']+=1
                        if a*b*v <= e*w:
                            totals['last_under_bound']+=1
                            require(gcd(a,d)>1 or gcd(b,f)>1, 'last long')
        checks[e]=dict(totals)
    return checks


def cycle_check(rows):
    t=len(CYCLE)
    e=prod(prod(rows[x][1][:-1]) for x in CYCLE)-10**t
    end=min(CYCLE)
    y=CYCLE.index(end)
    u=prod(rows[CYCLE[y-1]][1][:-1])
    n=1
    while len(rows[CYCLE[y-n-1]][1])==1:
        n+=1
    x=CYCLE[y-n]
    k,nu=shifted_bound(t,n,e,u,x%10,end)
    return dict(period=t, end=end, head=x, length=n, cofactor=u, order=nu, nearest=k, gap=e)


if __name__=='__main__':
    rows,_=check('million.tsv.gz',10**6)
    print(json.dumps(dict(certified_edges=len(rows), words=real_words(rows),
                          cycle=cycle_check(rows), binomial=binomial_tests(),
                          formal_cubics=exceptional_tests(), long_blocks=long_block_checks()),indent=2,sort_keys=True))
