"""Replay actual first descents and the bounded gap obstruction for a long final pure block."""
from collections import Counter
from fractions import Fraction
from math import gcd, lcm, prod
from pathlib import Path
import json

from boundary_words import check_prime_witness
from verify import check, prime_sieve, require

ROOT = Path(__file__).resolve().parent
PRIMITIVE = (7, 17, 19, 23, 29, 47, 59, 61, 97)
GAP_CAP = 10_000_000


def height(x):
    return x - x // 10


def residues(q):
    logs = {}
    a = 1
    while a not in logs:
        logs[a] = len(logs)
        a = 10*a % q
    require(a == 1, ('multiplicative order', q))
    return logs


def first_descents(rows):
    counts = Counter()
    for z, (rank, fs) in rows.items():
        following, u = fs[-1], prod(fs[:-1])
        require(u*height(following) == 10*height(z) + u*(following % 10)//10, ('edge', z))
        if z < 11 or rank == 0:
            continue
        x = block = z
        length = steps = reductions = 0
        aggregate = 1
        while rows[x][0] > 0:
            fs = rows[x][1]
            y, u = fs[-1], prod(fs[:-1])
            steps += 1
            length += 1
            aggregate *= u
            if 2*steps <= z:
                require(aggregate*y <= 10**steps*(z+2*steps), ('surviving prefix', z, steps))
            if y < z:
                gap = block-y
                e = u-10**length
                d, f = block % 10, y % 10
                c, remainder = divmod(e*f, 10)
                require(block >= z and e > 0 and remainder == d and 0 <= c < e, ('terminal', z))
                require(9*e*y+d == 10**length*(9*gap+d), ('gap formula', z))
                require(e*height(y) == 10**(length-1)*(9*gap+d)+c, ('height', z))
                if c == 0:
                    counts['no_carry'] += 1
                    counts['no_carry_after_an_earlier_reduction'] += int(reductions > 0)
                    if gcd(y, 10) == 1 and gcd(u, 10) == 1:
                        power = 10**(length-1)
                        require(height(y) % power == 0 and gcd(height(y)//power, 10) == 1, 'exact valuations')
                counts['complete'] += 1
                if 2*steps <= z:
                    require(y <= 10**steps*(z-y+2*steps), ('first descent duration', z))
                    counts['duration_bound'] += 1
                break
            if u > 1:
                block, length, reductions = y, 0, reductions+1
            x = y
    return dict(sorted(counts.items()))


def transfer_traces(rows, seeds):
    totals = Counter()
    sample = None
    for p in seeds:
        if rows[p][0] == 0:
            continue
        path = [p]
        while rows[path[-1]][0] > 0:
            path.append(rows[path[-1]][1][-1])
        floor = None
        valleys = []
        for i in reversed(range(len(path))):
            if floor is None or path[i] < floor:
                valleys.append(i)
                floor = path[i]
        valleys.reverse()
        paid, scaled, transfer_ids = Fraction(), [], set()
        for j, (a, b) in enumerate(zip(valleys, valleys[1:])):
            start, head, end = path[a], path[a+1], path[b]
            eta = 10*height(start)-height(end)
            require(eta >= 0, 'height loss')
            paid += Fraction(eta, 10**(j+1))
            records = [head]
            for i in range(a+2, b+1):
                if path[i] < records[-1]:
                    records.append(path[i])
                    u = Fraction(height(path[i]), 10**(j+1))
                    require(not scaled or scaled[-1] > u, 'chronological endpoint order')
                    scaled.append(u)
                    transfer_ids.add(j)
            require(records[-1] == end, 'last floor')
            for k in (1, 3, 7, 21, 51, 57, 69, 87, 4524261):
                marks = [height(r) for r in records if height(r) % k == 0]
                require(k*max(len(marks)-1, 0) <= height(head)-height(end) <= eta, 'marked gap')
        require(paid+Fraction(height(path[valleys[-1]]), 10**(len(valleys)-1)) == height(path[valleys[0]]),
                'finite telescoping')
        totals['traces'] += 1
        totals['two_paid_events'] += int(len(scaled) >= 2)
        totals['cross_transfer'] += int(len(transfer_ids) >= 2)
        if p == 149:
            prefix = path[:5]
            require(prefix == [149, 1499, 283, 2833, 977], 'two-transfer prefix')
            pays = [Fraction(height(prefix[i]), 10**(j+1)) for j, i in enumerate((2, 4))]
            require(pays == [Fraction(51, 2), Fraction(44, 5)] and pays[0] > pays[1], 'two actual events')
            require(prefix[0] < min(prefix[1:]) and prefix[2] < min(prefix[3:]) and
                    prefix[2] < prefix[1] and prefix[4] < prefix[3], 'finite suffix minima')
            sample = {'truncated_after_edges': 4, 'path': prefix, 'valley_times': [0, 2, 4],
                      'paid_heights': list(map(str, pays))}
    return {'counts': dict(totals), 'example_149': sample}


def combine(a, m, b, n):
    common = gcd(m, n)
    if (b-a) % common:
        return None
    k = (b-a)//common * pow(m//common, -1, n//common) % (n//common)
    return a+m*k, lcm(m, n)


def primitive_condition(e, d, gap, qs, logs):
    a, period = 0, 1
    for q in qs:
        coeff = (9*gap+d) % q
        if coeff == 0:
            return None
        exponent = logs[q].get((d*pow(coeff, -1, q)-e) % q)
        if exponent is None:
            return None
        result = combine(a, period, exponent, q-1)
        if result is None:
            return None
        a, period = result
    return a, period


def exponent_first_candidates(d, logs):
    # Independently start with h mod 11088. The first five prime congruences and
    # the decimal digit fix a single gap mod 15080870, larger than GAP_CAP.
    first = PRIMITIVE[:5]
    period = lcm(*(q-1 for q in first))
    modulus = prod(first)
    g5 = set()
    for h in range(period):
        u = (pow(10, h, modulus)+7) % modulus
        if gcd(u, modulus) > 1:
            continue
        r = (d*pow(u, -1, modulus)-d)*pow(9, -1, modulus) % modulus
        g, step = combine(r, modulus, (d-3*d) % 10, 10)
        if g == 0:
            g = step
        if g <= GAP_CAP:
            g5.add(g)
    answer = {}
    for g in sorted(g5):
        conditions = []
        for q in PRIMITIVE:
            exponents = [i for i in range(q-1) if ((pow(10, i, q)+7)*(9*g+d)-d) % q == 0]
            if len(exponents) != 1:
                break
            conditions.append((exponents[0], q-1))
        if len(conditions) == len(PRIMITIVE) and all((a-b) % gcd(m, n) == 0
                for a, m in conditions for b, n in conditions):
            answer[g] = conditions
    return answer


def five_prime_limits(logs):
    qs = PRIMITIVE[:5]
    period, modulus = lcm(*(q-1 for q in qs)), prod(qs)
    report = []
    for e in (1, 3, 7, 11):
        for d in (3, 9):
            f = d*pow(e, -1, 10) % 10
            by_length = []
            for h in range(period):
                u = (pow(10, h, modulus)+e) % modulus
                if gcd(u, modulus) != 1:
                    continue
                r = (d*pow(u, -1, modulus)-d)*pow(9, -1, modulus) % modulus
                g, step = combine(r, modulus, (d-f) % 10, 10)
                by_length.append((g or step, h))
            first, h = min(by_length)
            by_gap = next(g for g in range((d-f) % 10 or 10, first+1, 10)
                          if primitive_condition(e, d, g, qs, logs) is not None)
            require(by_gap == first, ('five-prime bound', e, d))
            report.append({'excess': e, 'digit': d, 'min_gap': first, 'h_class': h,
                           'period': period, 'allowed_classes': len(by_length)})
    return report


def modular_gap_certificate():
    logs = {q: residues(q) for q in PRIMITIVE}
    prime = prime_sieve(577)
    require(all(prime[q] and len(logs[q]) == q-1 for q in PRIMITIVE), 'primitive roots')
    require(prime[71] and len(residues(71)) == 35, 'proper subgroup at 71')
    records = {}
    for d in (3, 9):
        candidates = {}
        for g in range((d-3*d) % 10, GAP_CAP+1, 10):
            candidate = primitive_condition(7, d, g, PRIMITIVE, logs)
            if candidate is not None:
                candidates[g] = candidate
        by_h = exponent_first_candidates(d, logs)
        require(set(candidates) == set(by_h), ('gap-first and exponent-first agree', d))
        witnesses = []
        for g, (h, period) in candidates.items():
            require(period % 35 == 0 and all(h % m == a for a, m in by_h[g]), 'common exponent')
            # From 9 E x = (10^h+E)(9g+d) - d - E*d, E=7.
            x = ((pow(10, h, 71)+7)*(9*g+d)-d-7*d)*pow(63, -1, 71) % 71
            raw = x
            hit = None
            for i in range(35):
                if raw == 0:
                    hit = i
                    break
                raw = (10*raw+d) % 71
            require(hit is not None, ('earlier composite', g, d))
            witnesses.append({'gap': g, 'h_mod_period': h, 'period': period,
                              'x_mod_71': x, 'zero_index_mod_71': hit})
        records[str(d)] = witnesses
    require(prime[577] and pow(10, 482, 577) == 49, 'fixed-gap witness')
    return {'local_excess': 7, 'gap_limit_inclusive': GAP_CAP, 'min_block_length': 96,
            'primitive_primes': list(PRIMITIVE), 'nine_prime_survivors': records,
            'survivors_after_71': 0, 'five_prime_limits': five_prime_limits(logs)}


def main():
    rows, seeds = check('million.tsv.gz', 10**6)
    check_prime_witness()
    witness = json.loads((ROOT/'long-record-primes.json').read_text())['states']
    require(height(witness[6]) == 229385972100000 and 3*(witness[6] % 10) == witness[0] % 10, 'six-step witness')
    result = {'graph_edges': len(rows), 'first_descents': first_descents(rows), 'traces': transfer_traces(rows, seeds),
              'six_step_endpoint_height': height(witness[6]), 'gap_certificate': modular_gap_certificate()}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
