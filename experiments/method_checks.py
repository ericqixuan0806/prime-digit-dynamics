"""Check running minima, distinct 21-adic residue classes, and the pure-block order bound."""
from fractions import Fraction
from itertools import product
from math import gcd, prod
from pathlib import Path
import json

from boundary_words import affine_word, return_words
from verify import check, require

HERE = Path(__file__).resolve().parent


def residue_counts(depth):
    words = []
    for steps in return_words():
        a, m, c = affine_word(steps)
        transitions = [0]
        for source in range(1, 13):
            y = source
            for cofactor, digit in steps:
                y = (10*y+digit)*pow(cofactor, -1, 13) % 13
                if y == 0:
                    break
            transitions.append(y)
        words.append((a, m, c, transitions))
    # A level stores all complete schedules of the same total 21-exponent.
    levels = [[(1, 1, 0, tuple(range(13)))]]
    result = []
    for j in range(1, depth+1):
        current = []
        classes = set()
        kept = 0
        for a, m, c, transitions in words:
            exponent = {21: 1, 441: 2}[m]
            if exponent > j:
                continue
            for A, M, C, previous in levels[j-exponent]:
                slope, modulus, intercept = a*A, m*M, a*C+M*c
                source = -intercept*pow(slope, -1, modulus) % modulus
                require(modulus == 21**j and source not in classes, ('different classes',j,source))
                classes.add(source)
                after = tuple(transitions[r] for r in previous)
                kept += int(any(after))
                current.append((slope,modulus,intercept,after))
        expected = 10*len(levels[j-1]) + (50*len(levels[j-2]) if j>=2 else 0)
        require(len(classes)==expected, ('complete words at exponent', j))
        result.append({'exponent':j, 'distinct_classes':len(classes), 'classes_surviving_13':kept})
        levels.append(current)
    return result


def check_repeated_words():
    words = list(return_words())
    checked = 0
    copies = 3
    for count in (1, 2):
        for pieces in product(words, repeat=count):
            steps = sum(pieces, ())
            A, M, C = affine_word(steps)
            require(M < A and 0 < C < 9*A and len(steps) <=
                    7*sum(1 if affine_word(piece)[1] == 21 else 2 for piece in pieces),
                    'height and intercept')
            modulus = M**copies
            residue = -C*pow(A-M, -1, modulus) % modulus
            seed = residue+modulus*((7-residue)*pow(modulus, -1, 10) % 10+10)
            endpoint = seed
            for _ in range(copies):
                for cofactor, digit in steps:
                    raw = 10*endpoint+digit
                    require(endpoint % 10 == digit and raw % cofactor == 0, 'repetition step')
                    following = raw//cofactor
                    require(following > endpoint, 'ordinary integer ascent')
                    endpoint = following
            defect = (A-M)*seed+C
            require(defect % modulus == 0 and
                    modulus*((A-M)*endpoint+C) == A**copies*defect,
                    'repetition divisor')
            checked += 1
    return {'words_of_one_or_two_returns':checked, 'copies_per_integer_lift':copies}


def verify_record_floors(rows):
    count = 0
    interior = 0
    witness = None
    for seed, (rank, _) in rows.items():
        if seed < 11 or rank == 0:
            continue
        x = floor = seed
        digits = Fraction(1)
        floor_product = Fraction(1)
        cofactor_product = 1
        path = [seed]
        cofactors = []
        while rows[x][0] > 0:
            factors = rows[x][1]
            y, u = factors[-1], prod(factors[:-1])
            D = 10*x+x%10
            margin = max(0, u*floor-D)
            require(D*floor == (D+margin)*min(floor,y), ('floor edge',seed,x))
            floor_product *= 1+Fraction(margin,D)
            cofactor_product *= u
            digits *= Fraction(D,10*x)
            cofactors.append(u)
            path.append(y)
            x, floor = y, min(floor,y)
            if x < seed:
                count += 1
                require(floor_product == Fraction(seed,x) and
                        Fraction(cofactor_product,10**len(cofactors)) == floor_product*digits,
                        ('full record',seed))
                nonunits = [i for i,m in enumerate(cofactors) if m>1]
                if seed>23333 and len(cofactors)>=6:
                    for i,k in zip(nonunits, nonunits[1:]):
                        if k < len(cofactors)-1 and k-i<=5 and any(path[a]>path[a+1] for a in (i,k)):
                            interior += 1
                if seed==120049:
                    require(path==[120049,1200499,12004999,6318421,63184211,142403,109541]
                            and cofactors==[1,1,19,1,4437,13],'interior witness')
                    require(min(path[1:-1])>seed and path[4]>400*path[5] and 10*seed<11*x,
                            'interior gross and net ratios')
                    witness={'path':path,'cofactors':cofactors,'gross_ratio':str(Fraction(path[4],path[5])),
                             'terminal_floor_ratio':str(floor_product),'excess':cofactor_product-10**len(cofactors)}
                break
    require(witness is not None,'verified witness present')
    return {'completed_first_descents':count,'interior_pairs_on_long_records':interior,'example':witness}


def check_orders(rows):
    heads = {fs[-1] for _,fs in rows.values() if len(fs)>1 and fs[-1]>=11}
    tested = early = 0
    for x in heads:
        path = [x]
        while len(rows[path[-1]][1])==1:
            path.append(rows[path[-1]][1][-1])
        h = len(path)
        for q in set(rows[path[-1]][1][:-1]):
            if gcd(q,90)>1:
                continue
            tested += 1
            order = next((k for k in range(1,h+1) if pow(10,k,q)==1),None)
            if order is None:
                continue
            early += 1
            require(h<2*order and q==path[h-order] and 10**(h-order)*x<=q<=(10**order-1)//9,
                    ('order and height',x,h,q,order))
    return {'block_prime_checks':tested,'early_returns_observed':early}


def main():
    rows,_ = check('million.tsv.gz',10**6)
    out={'real_records':verify_record_floors(rows),'return_classes':residue_counts(4),
         'orders_on_graph_blocks':check_orders(rows),'repeated_words':check_repeated_words()}
    print(json.dumps(out,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
