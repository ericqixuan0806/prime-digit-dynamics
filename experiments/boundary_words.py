"""Replay the record, return-word and two-reduction obstructions with integer arithmetic."""
from collections import Counter
from functools import cache
from itertools import product
from math import gcd, prod
from pathlib import Path
import json

from verify import check, require

ROOT = Path(__file__).resolve().parent


def regular(x):
    return x % 10 in (3, 9) and (9*x + x%10) % 7 == 0


def runs(path, cofactors):
    start = 0
    for i, p in enumerate(path[:-1]):
        if cofactors[p] > 1:
            yield i+1-start, cofactors[p], path[start], path[i+1]
            start = i+1
    require(start == len(path)-1, ('incomplete run list', path))


def check_graph(rows):
    cofactors = {p: prod(fs[:-1]) for p, (_, fs) in rows.items()}
    successor = {p: fs[-1] for p, (_, fs) in rows.items()}

    @cache
    def record(p):
        x = p
        path = [x]
        while rows[x][0] > 0:
            x = successor[x]
            path.append(x)
            if x < p:
                return tuple(path)
        return ()

    counts = Counter()
    examples = {}
    low_records = {}
    for p in sorted(rows):
        path = record(p) if p >= 11 else ()
        if not path:
            continue
        t = len(path)-1
        blocks = list(runs(path, cofactors))
        m = prod(u for _, u, _, _ in blocks)
        e = m-10**t
        if e <= 9:
            low_records[p] = e
        if all(regular(x) for x in path):
            counts['regular_records'] += 1
            require((m*(path[-1]%10)-p%10)%70 == 0, ('regular transport', p))
            if e <= 9:
                require((e, p%10, path[-1]%10, t%6) == (7, 3, 9, 5), ('regular low record', p))
                counts['regular_low_records'] += 1
        if p <= 77 or p%10 != 7 or len(blocks) != 2 or t < 3:
            continue
        counts['two_reductions_from_seven'] += 1
        (a,u,_,_), (b,v,x,y) = blocks
        require(a<=2 and u%3==0 and u%7!=0, ('first division', p))
        if m%7 == 0:
            require(t<=7, ('length bound', p))
            counts['two_reductions_with_seven_factor'] += 1
        if t < 5:
            continue
        require(b>=3 and x%10 in (3,9) and u in (3,9,39,69,93), ('first cofactor', p))
        require(v%3!=0 and m%27!=0, ('three valuation', p))
        closing_factors = set(rows[path[-2]][1][:-1])
        for q in closing_factors:
            require(q<=y<p and all(pow(10,i,q)!=1 for i in range(1,b+1)), ('final order', p,q))
        counts['long_two_reductions_from_seven'] += 1
        if 'long_two_reductions' not in examples:
            examples['long_two_reductions'] = {'path': path, 'runs': blocks, 'excess': e}
    for p,e in low_records.items():
        y = record(p)[-1]
        bridge = 0
        while rows[y][0] > 0:
            if y in low_records:
                s = record(y)
                counts['ordered_low_pairs_with_pure_bridge'] += 1
                if e==3 and low_records[y]==7 and min(len(record(p)),len(s))>=3:
                    counts['ordered_long_three_seven_pairs'] += 1
                    if len(record(p))>=7 and all(cofactors[x]==1 for x in record(p)[:-2]) and p%10==9:
                        j = (4,2,3,5,None,1)[(len(record(p))-1)%6]
                        h,u,_,_ = next(runs(s,cofactors))
                        require(j is not None and 2<=h and bridge+h<j and u>=11,
                                ('forced internal division',p,y))
            if cofactors[y] != 1:
                break
            bridge += 1
            y = successor[y]
    heads = {successor[p] for p,u in cofactors.items() if u>1 and successor[p]>7}
    for p in sorted(heads):
        block = [p]
        while cofactors[block[-1]]==1:
            block.append(successor[block[-1]])
        counts['distinct_interdivision_heads'] += 1
        if len(block)>=6:
            require(all(regular(x) for x in block), ('long interdivision run',p))
            counts['long_interdivision_heads'] += 1
    for key in ('regular_low_records', 'ordered_long_three_seven_pairs'):
        counts.setdefault(key, 0)
    return {'counts':dict(sorted(counts.items())), 'examples':examples}


def exit_table():
    times=[]
    for r in range(6):
        endpoints=[y for y in range(7) if ((10**r+3)*(9*y+3)-10**r*3)%7==0]
        if not endpoints:
            times.append(None)
            continue
        require(len(endpoints)==1 and endpoints[0]!=0, 'unique endpoint modulo seven')
        y=endpoints[0]
        j=next(k for k in range(1,6) if (10**k*(9*y+3)-3)%7==0)
        times.append(j)
    require(times==[4,2,3,5,None,1], 'exit deadlines')
    return times


def check_prime_witness():
    cert = json.loads((ROOT/'long-record-primes.json').read_text())
    proved = {2}
    for p,g,factors in cert['lucas_certificates']:
        require(p not in proved and p>2 and 1<g<p, ('Lucas node',p))
        require(len(factors)==len({q for q,_ in factors}) and
                all(q in proved and v>0 for q,v in factors), ('Lucas factor',p))
        require(prod(q**v for q,v in factors)==p-1 and pow(g,p-1,p)==1, ('Lucas product',p))
        require(all(gcd(pow(g,(p-1)//q,p)-1,p)==1 for q,_ in factors), ('Lucas orders',p))
        proved.add(p)
    path = cert['states']
    require(len(path)==8 and len(cert['edge_factors'])==7, 'witness shape')
    for x,y,fs in zip(path,path[1:],cert['edge_factors']):
        require(x in proved and fs==sorted(fs) and fs[-1]==y and all(q in proved for q in fs)
                and prod(fs)==10*x+x%10, ('true maximum prime factor',x))
    require(min(path[1:6])>path[0]>path[6] and all(len(fs)==1 for fs in cert['edge_factors'][:5])
            and prod(cert['edge_factors'][5][:-1])==10**6+3, 'six-step first descent')
    y=path[6]
    require(path[0]%10==9 and y%10==3 and y%10**6==333333 and regular(path[0]) and not regular(y),
            'digit exit')
    require(next(j for j in range(1,6) if (10**j*(9*y+3)-3)%7==0)==4, 'next seven')
    return {'certificate_nodes_except_two':len(proved)-1,'seed':path[0],'record_end':y,
            'next_true_cofactor':cert['edge_factors'][-1][0],'hypothetical_pure_hit_step':4}


def return_words():
    for divisors,digits in [((3,7),(7,9)),((9,7,7),(7,3,9))]:
        for lengths in product(range(1,3), *[range(1,6) for _ in digits[1:]]):
            steps=[]
            for h,u,d in zip(lengths,divisors,digits):
                steps.extend([(1,d)]*(h-1))
                steps.append((u,d))
            yield tuple(steps)


def affine_word(steps):
    C,M=0,1
    for u,d in steps:
        C=10*C+M*d
        M*=u
    return 10**len(steps),M,C


def check_return_lifts():
    words=list(return_words())
    units=[y for y in range(21) if gcd(y,21)==1]
    for steps,y in product(words,units):
        r=y
        for u,d in reversed(steps):
            r=19*(u*r-d)%21
            require(gcd(r,21)==1,('reverse unit',steps,y))
    for left,right in product(words,repeat=2):
        steps=left+right
        A,M,C=affine_word(steps)
        # Fix the last integer modulo both 10*A and 21. This also makes the first digit 7.
        period=10*A
        y=(C+7*A)*pow(M,-1,period)%period
        y+=period*((1-y)*pow(period,-1,21)%21+21)
        x=y
        for u,d in reversed(steps):
            previous,rem=divmod(u*x-d,10)
            require(rem==0 and 7<previous<x and previous%10==d and gcd(previous,21)==1,
                    ('integer lift',left,right))
            x=previous
        require(A*x+C==M*y and x%M==(-C*pow(A,-1,M))%M, 'unique starting class')
    counts=[1,60]
    for _ in range(2,13):
        counts.append(10*counts[-1]+50*counts[-2])
    require(21*(-97)==100*(-97)+97*79 and gcd(97*79,21)==1, 'rational fixed point')
    return {'words':len(words),'unit_endpoints_per_word':len(units),'ordered_pairs_lifted':len(words)**2,
            'prefix_counts_at_thresholds_0_to_12':counts}


def factor(n):
    factors=[]
    d=2
    while d*d<=n:
        while n%d==0:
            factors.append(d)
            n//=d
        d=3 if d==2 else d+2
    if n>1:
        factors.append(n)
    return factors



def mixed_second_division():
    # t >= 96 and t = 2 (mod 6) force no bridge and a division at step two.
    # Its cofactor is a prime q < 100. The endpoint y satisfies 100*y+33 = 0 modulo q.
    rows = []
    for q in range(11, 100):
        if factor(q) != [q]:
            continue
        order = next(i for i in range(1, q) if pow(10, i, q) == 1)
        s_class = next((i for i in range(order) if (pow(10, i, q)+7) % q == 0), None)
        if s_class is None:
            continue
        y = -33 * pow(100, -1, q) % q
        time_classes = []
        for i in range(order):
            if (i-2) % gcd(6, order):
                continue
            A = pow(10, i, q)
            B = ((A+3)*(9*y+3)*pow(A, -1, q)-3) % q
            z = (B-9)*pow(9, -1, q) % q
            require((100*A*(9*z+12)-3*(A+3)) % q == 0, ('elimination', q, i))
            avoided = True
            state = z
            for _ in range(order):
                if state == 0:
                    avoided = False
                state = (10*state+9) % q
            require(state == z and avoided == all((pow(10,j,q)*B-9)%q for j in range(order)),
                    ('earlier prime obstruction', q, i))
            if avoided:
                time_classes.append(i)
        rows.append({'prime':q, 'order':order, 'next_length_residue':s_class,
                     'previous_length_residues':time_classes})
    surviving = [(r['prime'],r['order'],r['next_length_residue'])
                 for r in rows if r['previous_length_residues']]
    require(surviving == [(17,16,1), (29,28,6), (43,21,14),
                          (53,13,3), (67,33,20), (71,35,34)], 'six possible early primes')
    require(all(s % gcd(780,o) for _,o,s in surviving), 'simultaneous exclusion')
    return rows


def return_count_mod13():
    # Generate the graph forwards from the source. Lean sums incoming words backwards.
    incoming = {a: [[] for _ in range(13)] for a in (1,2)}
    for word in return_words():
        a = {21:1, 441:2}[prod(u for u,_ in word)]
        for x in range(1,13):
            y = x
            for u,d in word:
                y = (10*y+d)*pow(u,-1,13) % 13
                if not y:
                    break
            if y:
                incoming[a][y].append(x)
    upper = [0,77,77,23,51,1,70,78,82,45,80,131,98]
    lower = [0,204,203,60,135,0,185,207,216,119,211,347,260]

    def total(y, a, weights):
        return sum(weights[x] for x in incoming[a][y])

    high_slack = [181**2*upper[y] - 181*20*total(y,1,upper) - 20**2*total(y,2,upper)
                  for y in range(13)]
    low_slack = [9*total(y,1,lower) + total(y,2,lower) - 81*lower[y] for y in range(13)]
    require(min(high_slack + low_slack) >= 0, 'integer weight certificates')
    prev = [0]*13
    now = [0]+[1]*12
    counts = []
    for j in range(13):
        require(all(lower[y]*9**j <= 3123*now[y] and
                    20**j*now[y] <= upper[y]*181**j for y in range(13)), ('word counts', j))
        counts.append(sum(now))
        prev,now = now,[total(y,1,now)+total(y,2,prev) for y in range(13)]
    require(181**250 < 20**250 * 21**181, 'exponent below 0.724')
    return {'edge_counts':[sum(map(len,incoming[a])) for a in (1,2)],
            'upper_weights':upper, 'upper_slacks':high_slack,
            'lower_weights':lower, 'lower_slacks':low_slack,
            'total_by_exponent_0_to_12':counts}

def check_mixed_family():
    steps = [1]*5 + [1000003, 1, 1, 941, 1, 1, 1, 10627]
    initial = 10176972864159
    slope = 10*prod(steps)
    forms = [(slope, initial)]
    digit = 9
    for u in steps:
        a,b = forms[-1]
        require((10*a)%u==0 and (10*b+digit)%u==0, ('integral affine form',u))
        forms.append((10*a//u, (10*b+digit)//u))
        digit = digit*pow(u,-1,10)%10
        require(forms[-1][1]%10==digit and forms[-1][0]%10==0, 'transport of decimal digit')
    require(len(forms)==14 and all(a>0 for a,_ in forms), 'positive forms')
    require(all(b*c<d*a for i,(a,b) in enumerate(forms) for c,d in forms[i+1:]),
            'distinct intercept-to-slope ratios')
    primes = {2,3,5,7,11,13,941,10627,1000003}
    require(all(factor(q)==[q] for q in primes), 'parameter primes')
    require(all(set(factor(u))<=primes for u in steps), 'slope factors')
    witnesses={}
    for q in sorted(primes):
        w=next(i for i in range(q) if all((a*i+b)%q for a,b in forms))
        witnesses[str(q)]=w
    require(all(forms[i][0]>forms[0][0] for i in range(1,6)) and forms[6][0]<forms[0][0]
            and all(forms[i][0]>forms[6][0] for i in range(7,13)) and forms[13][0]<forms[6][0],
            'strict first drops for large parameters')
    short=[64556519,645565199,62676233,626762333,58575919]
    require(all(factor(x)==[x] for x in short), 'short mixed prime states')
    for p,q,u in zip(short,short[1:],(1,103,1,107)):
        require(10*p+p%10==u*q and q>u, 'short mixed true edge')
    return {'first_form':[slope,initial],'steps':steps,'sieve_witnesses':witnesses,
            'short_true_example':short}


def check_cycles():
    counts=Counter()
    for n in range(3,13):
        N=10**n+1
        primes=factor(N)
        divisors={1}
        for q in primes:
            divisors|={d*q for d in divisors}
        R=(10**(n-1)-1)//9
        for u in sorted(divisors-{1,N}):
            v=N//u
            for d,f in product((3,9),(1,7)):
                x=10*d*R+u*f
                y=10**(n-1)*f+v*d*R
                if (x%10,y%10)!=(d,f):
                    continue
                require(u*y==10**(n-1)*x+d*R and v*x==10*y+f,('cycle equations',n))
                counts['integer_candidates']+=1
                primitive=True
                for q in set(factor(u)):
                    order=next(i for i in range(1,2*n+1) if pow(10,i,q)==1)
                    if order<2*n:
                        require(order<n and any((10**i*x+d*((10**i-1)//9))%q==0
                                                for i in range(n-1)),('earlier composite',n,x,q))
                        primitive=False
                if primitive:
                    require(u%(2*n)==1 and n%5!=0,('long cofactor congruence',n))
                    counts['pass_order_and_digit_conditions']+=1
                if n>=7 and (9*x+d)%7==0 and primitive:
                    if f==7:
                        require(n%6==2,('short digit seven',n))
                    if n%7==0:
                        require(n%6 in (0,2,3),('period multiple of seven',n))
    return {'periods_tested':[3,12], 'counts':dict(counts)}


def main():
    rows,_=check('million.tsv.gz',10**6)
    result={'graph':check_graph(rows),'six_step_witness':check_prime_witness(),'seven_exit_times':exit_table(),
            'return_lifts':check_return_lifts(),'return_count_mod13':return_count_mod13(),
            'mixed_family':check_mixed_family(),'mixed_second_division':mixed_second_division(),
            'cycle_models':check_cycles()}
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
