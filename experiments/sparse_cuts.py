"""T32 and T33. integer Sylvester determinants, signed coefficient groups and genuine prefixes."""
from collections import Counter
import json
from math import factorial, gcd, prod

from centered_cuts import decimal_order
from two_block_descents import complete_words
from verify import check, require


def determinant(rows):
    """Fraction-free elimination, with exact division at every step."""
    a = [row[:] for row in rows]
    n = len(a)
    sign, previous = 1, 1
    for col in range(n-1):
        pivot = next((r for r in range(col,n) if a[r][col]), None)
        if pivot is None:
            return 0
        if pivot != col:
            sign *= -1
            a[col],a[pivot] = a[pivot],a[col]
        p = a[col][col]
        for r in range(col+1,n):
            for c in range(col+1,n):
                num = p*a[r][c]-a[r][col]*a[col][c]
                a[r][c],rem = divmod(num,previous)
                require(rem==0, 'inexact determinant')
            a[r][col] = 0
        previous = p
    return sign*a[-1][-1]


def sylvester(g,h):
    """Ascending coefficient vectors. Return zero for the zero polynomial."""
    j = len(g)-1
    d = max((i for i,a in enumerate(h) if a), default=-1)
    if d<0:
        return 0
    h = h[:d+1]
    matrix = [[0]*m+g+[0]*(d-m-1) for m in range(d)]
    matrix += [[0]*m+h+[0]*(j-m-1) for m in range(j)]
    value = determinant(matrix)
    require(abs(value)<=factorial(j+d)*max(map(abs,g))**d*max(map(abs,h))**j,
            'coefficient bound')
    return value


def evaluate(g,x):
    v = 0
    for c in reversed(g):
        v = v*x+c
    return v


def formal_cases():
    counts = Counter()
    # (e, gcd of prime valuations), with gcd(empty)=0.
    for e,b in ((1,0),(3,1),(7,1),(9,2),(11,1),(13,1),(27,3),(81,4),(243,5)):
        for j in range(1,10):
            for rho in range(j):
                g = [e]+[0]*(j-1)+[10**rho]
                common = gcd(b,j,rho)
                q = next((p for p in (3,5,7) if common%p==0), None)
                if q:
                    root = next(k for k in range(1,10) if k**q==e)
                    h = [root]+[0]*(j//q-1)+[10**(rho//q)]
                    require(not sylvester(g,h) and len(h)<len(g), 'proper common factor')
                    counts['proper_factors'] += 1
                for h in ([1]+[0]*(j-1)+[-1], [i+1 for i in range(j+1)],
                          [-3]*j+[2], [2*c for c in g]):
                    value = sylvester(g,h)
                    div = gcd(evaluate(g,100),evaluate(h,100))
                    require(value%div==0,'shared evaluation')
                    if not q:
                        proportional = all(h[i]*g[-1]==g[i]*h[-1] for i in range(j+1))
                        require((value==0)==proportional, 'irreducible test')
                        counts['irreducible_tests'] += 1
                    counts['determinants'] += 1
    # A concrete failed inference when t is a multiple of three.
    X = 10**18
    require((X**3+1)%(X+1)==0 and sylvester([1,0,0,1],[1,1])==0, 'odd common factor')
    require((X**3+1)%(X+1)**2!=0, 'insufficient multiplicity')
    return dict(counts=dict(counts), odd_factor_example=dict(t=54, e=1, A=X+1, j=3))


def prefixes(rows):
    counts, by_r = Counter(),Counter()
    for z,y,blocks in complete_words(rows):
        if len(blocks)<3:
            continue
        by_r[len(blocks)] += 1
        t = sum(n for n,_,_ in blocks)
        W = 10**t
        M = prod(a for _,_,a in blocks)
        e = M-W
        # An integral center specific to this endpoint, not a common limit.
        D = 10**max(0,t-decimal_order(9*y+y%10))
        gamma = -D*e*(y%10)
        lam = (9*D*e*y-gamma)//W-D*(9*(z-y)+z%10)
        K = e*lam-gamma
        A,L,terms = 1,0,[]
        for m,(length,x,a) in enumerate(blocks):
            digit = x%10
            L += length
            if m:
                change = A*digit-prev
                require(19*change >= 10*A*digit, 'carry')
                terms.append((t-L+length,D*change))
            current = terms+[(t-L,-D*A*digit)]
            prev = A*digit
            A *= a
            successor = blocks[m+1][1] if m+1<len(blocks) else y
            F = 9*D*10**(t-L)*A*successor-(9*D*y-lam)*M
            require(F==K+sum(c*10**u for u,c in current) and F%A==0, 'prefix')
            counts['prefixes'] += 1
            # Small j stress-tests collisions. The asymptotic proof chooses j by pigeonhole.
            for j in range(1,min(t,5)+1):
                tau,rho = divmod(t,j)
                grouped = [((2*j*u+t)//(2*t), u, c) for u,c in current]
                scale = max(0,max(b*tau-u for b,u,c in grouped))
                g = [e]+[0]*(j-1)+[10**rho]
                h = [K*10**scale]+[0]*j
                for b,u,c in grouped:
                    h[b] += c*10**(scale+u-b*tau)
                require(evaluate(g,10**tau)==M and evaluate(h,10**tau)==10**scale*F,
                        'simultaneous evaluation')
                interior = {b for b,u,c in grouped if 0<b<j}
                require(all(h[b] for b in interior),'interior cancellation')
                value = sylvester(g,h)
                require(value%A==0, 'determinant divisible by prefix product')
                counts['determinants'] += 1
                counts['interior_groups'] += len(interior)
                counts['singular'] += value==0
                if not value and h[0]*g[-1]==g[0]*h[-1] and not any(h[1:-1]):
                    counts['proportional'] += 1
    return dict(counts=dict(counts), words_by_blocks=dict(by_r))


def adaptive_precision():
    """T33 only. Simulated integer sizes, no real-log rounding for powers."""
    counts=Counter()
    for exponent in (3,6,9,12,20,50,100,200):
        t=10**exponent
        for i in range(1,21):
            for s in (exponent+1,10**(exponent//3),10**(exponent//2),t//100,t):
                lo,hi=1,t+1
                while hi-lo>1:
                    mid=(lo+hi)//2
                    if mid**(2*i+1)*s<=t:
                        lo=mid
                    else:
                        hi=mid
                require(lo**(2*i+1)*s<=t<hi**(2*i+1)*s,'integer root')
                counts['scales']+=1
                if lo<5:
                    counts['trivial']+=1
                    continue
                for j in sorted({1,lo,lo**i}):
                    require(j*j*lo<=t and j*s*lo<=t, 'varying degree')
                    counts['degree_checks']+=1
    return dict(counts)


if __name__ == '__main__':
    rows,_ = check('million.tsv.gz',10**6)
    print(json.dumps(dict(formal=formal_cases(), real=prefixes(rows), precision=adaptive_precision()),indent=2,sort_keys=True))
