"""Exact finite checks for complete-word congruences and two-block first descents."""
from collections import Counter
from fractions import Fraction
import json
from math import gcd, isqrt, prod

from verify import CYCLE, check, require


def complete_words(rows):
    for seed, (rank, _) in rows.items():
        if seed < 11 or not rank:
            continue
        cur = head = seed
        length, blocks = 0, []
        while rows[cur][0]:
            factors = rows[cur][1]
            successor = factors[-1]
            cofactor = prod(factors[:-1])
            length += 1
            if cofactor > 1:
                blocks.append((length, head, cofactor))
                length, head = 0, successor
            if successor < seed:
                require(not length, ('terminal cofactor', seed))
                yield seed, successor, blocks
                break
            cur = successor


def check_words(rows):
    totals, low = Counter(), Counter()
    examples = {}
    short_suffix_examples = []
    widest = None
    signs = set()
    for z, y, blocks in complete_words(rows):
        t = sum(h for h, _, _ in blocks)
        a = prod(entry[2] for entry in blocks[:-1])
        h, x, b = blocks[-1]
        Q = 10**h
        P = 10**(t-h)
        f, d, w = x % 10, z % 10, y % 10
        e, gap = a*b - P*Q, z-y
        require(e > 0 and e*y >= P*Q*gap, ('complete excess', z))
        require((9*e*y+a*f) % Q == 0 and e*w % 10 == d, ('full word', z))
        # Synthetic rational centers exercise both signs. No finite endpoint is called a limit.
        for B, K, shift in ((1, h, 0), (7, 2, 1), (13, h+2, 1), (10, 1, 0)):
            scale = 10**K
            N = 9*B*y//scale + shift
            J = 9*B*y-N*scale
            divisor = 10**min(h, K)
            rem = e*J+B*a*f
            require(rem % divisor == 0, ('centered', z, K))
            if abs(rem) < divisor:
                require(rem == 0, ('grid rigidity', z))
            signs.add((J>0)-(J<0))
        # Work forward from the first nonunit, independently of the last-block calculation.
        first_s, _, first_a = blocks[0]
        after = rows[z][1][-1]
        for _ in range(1, first_s):
            after = rows[after][1][-1]
        tail_steps = t-first_s
        tail_product, intercept, cur = 1, 0, after
        for _ in range(tail_steps):
            fs = rows[cur][1]
            intercept = 10*intercept+tail_product*(cur%10)
            tail_product *= prod(fs[:-1])
            cur = fs[-1]
        tail_power = 10**tail_steps
        require(cur==y and tail_product*y==tail_power*after+intercept, ('suffix affine',z))
        require(10*intercept<=9*tail_steps*tail_product, ('suffix budget',z))
        if tail_steps:
            require(10*intercept<9*tail_steps*tail_product, ('strict suffix budget',z))
        require(9*e*y+tail_power*d==10**t*(9*gap+d)+9*first_a*intercept, ('full suffix',z))
        if tail_steps>=2 and e<=7:
            totals['tail_at_least_two_small_excess'] += 1
            short_suffix_examples.append({'seed':z,'states':[head for _,head,_ in blocks]+[y],
                                         'lengths':[length for length,_,_ in blocks],
                                         'cofactors':[u for _,_,u in blocks],'total_excess':e})
        totals['first_descents'] += 1
        totals['centered_tests'] += 4
        if len(blocks) != 2:
            continue
        s, first, early = blocks[0]
        require(first == z and early == a and s+h == t, ('two block split', z))
        require(9*e*y == P*Q*(9*gap+d)+Q*(a*f-d)-a*f, ('two blocks', z))
        require(a < 2*P and b > Q and P*Q*gap <= e*y <= P*Q*(gap+3), ('two bounds', z))
        # Fix one rational center and test both complementary equations independently.
        L = Fraction(13, 7)
        alpha = e*L-(9*gap+d)
        beta = e*(9*y-L*P*Q)
        require(f*a*(Q-1) == alpha*P*Q+d*Q+beta, ('first equation', z))
        require((alpha*b-f*(Q-1))*P*Q == e*f*(Q-1)-b*(d*Q+beta), ('second equation', z))
        totals['two_reductions'] += 1
        record = {'seed': z, 'end': y, 'middle': x, 'lengths': [s,h],
                  'cofactors': [a,b], 'total_excess': e, 'net_gap': gap}
        if widest is None or (min(s,h), -z) > (min(widest['lengths']), -widest['seed']):
            widest = record
        if e in (1,3,7):
            low[e] += 1
            if e not in examples or z < examples[e]['seed']:
                examples[e] = record
    require(signs == {-1,0,1}, 'signed synthetic centers')
    return {'counts': dict(totals), 'two_by_small_total_excess': {e: low[e] for e in (1,3,7)},
            'smallest_observed_examples': examples, 'largest_observed_shorter_length': widest,
            'short_suffix_low_excess': sorted(short_suffix_examples,key=lambda row: row['seed'])}


def arithmetic_tables():
    # From 10^7 = 10 modulo 30030, multiplication by 10 preserves the six-step return.
    mod = 30030
    require(pow(10,7,mod) == 10, 'period starts at positive powers')
    residues = [(pow(10,t,mod)+7) % mod for t in range(1,7)]
    require(all(gcd(r,mod)==1 for r in residues), 'possible cofactor divisors')
    digits = (1,3,7,9)
    equality = [(a,f,w) for a in range(1,22) if gcd(a,mod)==1
                for f in (3,9) for w in digits if a*f<=7*w and (a*f-7*w)%10==0]
    require(equality == [(1,3,9),(1,9,7)], 'zero-remainder cases')
    require(all(gcd(9*f,b)==1 for f in digits for b in range(1,mod+1) if gcd(b,mod)==1),
            'coprime reduced denominators')
    # The general quadratic obstruction is integral and does not use primality.
    checks = 0
    for A in range(1,7):
        for C in range(1,7):
            for Q in (10,100,1000):
                for u in (1,3,10):
                    for E in (1,3,7):
                        divisor = gcd(A*Q+C, u*Q**2+E)
                        require((u*C*C+E*A*A) % divisor == 0, 'linear/quadratic divisor')
                        checks += 1
    return {'modulus': mod, 'six_residues': residues, 'zero_remainder_excess_7': equality,
            'quadratic_divisor_checks': checks}


def paired_endpoints():
    """Compare all divisors with an independent congruence search on the smaller factor."""
    rows = []
    for r in range(1,12):
        possible = []
        for f in (1,3,7,9):
            n = 10**r+21*f
            root = isqrt(n)
            divisors = set()
            for i in range(1,root+1):
                if n%i == 0:
                    divisors.update((i,n//i))
            def valid(b,q):
                return b>=17 and gcd(b,30030)==1 and (9*b)%10==f and q%21==10 and b*q==n
            full = {(b,n//b) for b in divisors if valid(b,n//b)}
            # CRT gives b mod 210, while q is 10 mod 21 and 9 mod 10.
            b0 = (21*9*f+190*10**(r-1))%210
            reduced = set()
            for b in range(b0 or 210,root+1,210):
                if valid(b,n//b):
                    reduced.add((b,n//b))
            for q in range(199,root+1,210):
                if valid(n//q,q):
                    reduced.add((n//q,q))
            require(full == reduced, ('two independent factor searches', r, f))
            possible.extend((b,q,f) for b,q in sorted(full))
        rows.append({'r':r,'before_power_test':possible})
    require([(row['r'],row['before_power_test']) for row in rows if row['before_power_test']]
            == [(8,[(17671,5659,9)])], 'paired-endpoint survivors')
    require(pow(10,215,17671)==1 and pow(-7,215,17671)==4742, 'excess-seven power obstruction')
    one = [(r,c,f) for r in range(1,12) for c in (1,3,9) for f in (3,9)
           if (f-10**r*c)%63==0]
    require(one==[(6,3,3),(6,9,9)], 'single reduction phase')
    return {'two_reduction_windows':rows,'survivors_after_power_test':0,
            'excluded_modulus':17671,'power':215,'ten_power':1,'negative_seven_power':4742,
            'single_reduction_classes_before_T18':one}


def cycle_blocks(rows):
    edges = [(p, prod(rows[p][1][:-1])) for p in CYCLE]
    divided = [i for i, (_,u) in enumerate(edges) if u>1]
    items = []
    for prev, end in zip(divided[-1:]+divided[:-1],divided):
        h = (end-prev) % len(edges)
        head = edges[(prev+1)%len(edges)][0]
        dest = edges[(end+1)%len(edges)][0]
        u = edges[end][1]
        require(9*u*dest+head%10 == 10**h*(9*head+head%10), ('cycle block', head))
        if u%3==0:
            require(h in (1,2) and head%10 in (1,7), ('factor three',head))
        items.append((h,head,u,dest))
    M = prod(u for _,u in edges)
    E = M-10**len(edges)
    for h,head,u,dest in items:
        require((9*E*dest+(M//u)*(head%10)) % (10**h)==0, ('cycle full word',head))
    return {'period':len(edges),'blocks':len(items),'adjacent_pairs':sum(h==1 for h,_,_,_ in items),
            'length_two_ending_in_three':sum(h==2 and u%3==0 for h,_,u,_ in items),'E_mod_3':E%3}


if __name__ == '__main__':
    rows, _ = check('million.tsv.gz', 10**6)
    report = {'certified_edges': len(rows), 'words': check_words(rows),
              'finite_arithmetic': arithmetic_tables(), 'paired_endpoints': paired_endpoints(),
              'known_cycle': cycle_blocks(rows)}
    print(json.dumps(report, indent=2, sort_keys=True))
