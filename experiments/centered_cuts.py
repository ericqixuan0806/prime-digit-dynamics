"""Check all complete first descents in the certified graph, with exact integers only."""
from collections import Counter
from math import gcd, prod
import json

from two_block_descents import complete_words
from verify import CYCLE, check, require


def decimal_order(x):
    require(x > 0, 'positive argument')
    n = 0
    while x % 10 == 0:
        x //= 10
        n += 1
    return n


def power_remainder(q, p, c, x, k, W, e):
    """Divide out the common power of ten *before* using the two divisibilities."""
    require((p*x-c) % q == (W+e) % q == 0, ('premises', q))
    g = gcd(W, x**k)
    r, u = W//g, x**k//g
    value = r*c**k + u*e*p**k
    require(r*x**k == u*W and value % q == 0, ('power remainder', q, k))
    if p > 0 and (k % 2 == 0 or c > 0):
        require(value >= q, ('positive remainder', q, k))
    return value


def replay(rows):
    count = Counter()
    signs = Counter()
    examples = {}
    for z, y, blocks in complete_words(rows):
        count['first_descents'] += 1
        t = sum(b[0] for b in blocks)
        s, _, a = blocks[0]
        h, W, Q = t-s, 10**t, 10**(t-s)
        M = prod(b[2] for b in blocks)
        d, w, e = z % 10, y % 10, M-W
        # Actual terminating decimal, never an assumption about a limiting orbit.
        u = max(0, t-decimal_order(9*y+w))
        D = 10**u
        L, rem = divmod(D*e*(9*y+w), W)
        require(rem == 0 and e > 0, ('center', z))
        L -= D*(9*(z-y)+d)
        K = e*L + D*e*w
        states, pre = [z], [1]
        for i in range(t):
            fs = rows[states[i]][1]
            states.append(fs[-1])
            pre.append(pre[-1]*prod(fs[:-1]))
        require(pre[-1] == M and states[-1] == y and min(states[:-1]) == z, ('full path', z))
        F = [9*D*10**(t-i)*pre[i]*x-(9*D*y-L)*M for i,x in enumerate(states)]
        require(F[t] == L*M and F[s] == K-D*d*Q, ('endpoints', z))
        # The suffix affine coefficients are reconstructed backwards, independently of F.
        tail, intercept = 1, 0
        for i in range(t-1,-1,-1):
            p = 10**(t-1-i)
            digit = states[i] % 10
            fs = rows[states[i]][1]
            m = prod(fs[:-1])
            tail, intercept = m*tail, p*digit+m*intercept
            require(F[i] == pre[i]*(L*tail-9*D*intercept), ('backward', z, i))
            require(F[i] % pre[i] == 0 and F[i+1]-F[i] == 9*D*digit*p*pre[i],
                    ('forward', z, i))
            count['steps'] += 1
            if F[i] > 0:
                require(pre[i] <= F[i] and F[i+1] <= (1+81*D)*p*F[i], ('growth', z, i))
                count['positive_steps'] += 1
        idx = 0
        for length, head, q in blocks:
            end = idx+length
            require(head == states[idx] and pre[end] == pre[idx]*q, ('block', z, idx))
            require(F[end]-F[idx] == D*(head%10)*(10**(t-idx)-10**(t-end))*pre[idx],
                    ('compressed', z, idx))
            idx = end
            count['blocks'] += 1
        if h == 0:
            continue
        signs['negative' if F[s] < 0 else 'zero' if F[s] == 0 else 'positive'] += 1
        if F[s] >= 0 and ('nonnegative' not in examples or z < examples['nonnegative']['z']):
            examples['nonnegative'] = dict(z=z, y=y, factors=[b[2] for b in blocks], e=e,
                                            D=D, first_cut=F[s])
        if -10*D*Q <= F[s] < 0 and a >= 12:
            require(F[s+1] > 0 and a <= 10*D*Q, ('sign crossing', z))
            exponent = 2*h+(h-1)*(h-2)//2
            require(M <= 90*D**2*(1+81*D)**(h-1)*10**exponent, ('triangular', z))
            require(t <= h*(h+1)//2+1+2*h+(h+1)*u, ('decimal', z))
            count['triangular_hypotheses'] += 1
        if h >= 2 and e <= 7:
            count['low_excess_multiple_tail_steps'] += 1
            if s >= 12:
                require(a > s and -10*D*Q <= F[s] < 0, ('small excess', z))
        if len(blocks) < 3:
            continue
        # Signed input A or B need not be positive in finite samples.
        n, last, c = blocks[-1]
        ell, middle, b = blocks[1]
        A, B = -F[s]//a, F[t-n]//pre[t-n]
        V, U = 10**n, 10**(h-n)
        require(a*A == D*d*Q-K and c*L == B+D*(last%10)*(V-1), ('first/last', z))
        for k in sorted({2, len(blocks)-1}):
            power_remainder(a,D*d,K,Q,k,W,e)
            power_remainder(c,D*(last%10),D*(last%10)-B,V,k,W,e)
            count['boundary_power_tests'] += 2
        value = power_remainder(b,D*(middle%10)*(10**ell-1),A,10**(h-ell),len(blocks),W,e)
        count['second_power_tests'] += 1
        if len(blocks) >= 4:
            J = 10**ell
            p2 = D*(a*(middle%10)*(J-1)-d*J)
            require(p2*10**(h-ell)+K == F[s+ell], ('two prefix cuts', z))
            power_remainder(a*b,p2,-K,10**(h-ell),len(blocks)-1,W,e)
            count['two_prefix_tests'] += 1
        if len(blocks) == 3:
            count['three_blocks'] += 1
            require(b*B == D*(middle%10)*(U-1)*V-A, ('middle', z))
            if A > 0 and B > 0:
                require(value > 0 and L > 0, ('positive cubic', z))
                count['three_positive_A_B'] += 1
            if 5*t > 9*h:
                count['three_with_5t_gt_9h'] += 1
                if 'short' not in examples or z < examples['short']['z']:
                    examples['short'] = dict(z=z,y=y,t=t,h=h,e=e,states=states,
                                             factors=[b[2] for b in blocks])
            if e <= 7:
                examples[str(z)] = dict(z=z,y=y,t=t,h=h,e=e,A=A,B=B,D=D,L=L,states=states)
    require(count['first_descents']==102245 and count['three_blocks']==2711, 'graph coverage')
    return dict(counts=dict(count), first_cut_signs=dict(signs), examples=examples)


def odd_cancellations():
    # Pure integer divisibility tests only. No orbit or primality claims.
    total = 0
    for j in (3,5,7):
        for tau in range(1,9):
            for delta in range(4):
                X, W = 10**(tau+delta), 10**(j*tau)
                for p in (1,3,9):
                    K = -p*10**delta
                    value = power_remainder(10**tau+1,p,K,X,j,W,1)
                    require(value == 0, ('odd cancellation',j,tau,delta,p))
                    total += 1
    return dict(tests=total, exponents=[3,5,7], orbit_assumed=False)


def cycles(rows):
    n = len(CYCLE)
    M = prod(prod(rows[p][1][:-1]) for p in CYCLE)
    E = M-10**n
    tests = Counter()
    for i,x in enumerate(CYCLE):
        require(E*x >= (x%10)*10**(n-1), ('rotated digit', x))
        tests['rotations'] += 1
        if len(rows[CYCLE[i-1]][1]) == 1:
            continue
        y, length = x, 1
        while len(rows[y][1]) == 1:
            y = rows[y][1][-1]
            length += 1
        tests['blocks'] += 1
        for q in sorted(set(rows[y][1][:-1])):
            if gcd(q,90) > 1:
                continue
            tests['block_prime_pairs'] += 1
            for o in range(1,length+1):
                if pow(10,o,q)==1:
                    tests['early_returns'] += 1
                    require(9*(x%10)*10**(n-1+length-o) < E*10**o, ('return', x,q,o))
    return dict(period=n, gap=E, counts=dict(tests), early_returns=tests['early_returns'])


if __name__ == '__main__':
    rows, _ = check('million.tsv.gz',10**6)
    print(json.dumps(dict(edges=len(rows), centered=replay(rows), cycle=cycles(rows),
                          formal_odd_cancellations=odd_cancellations()),
                     indent=2,sort_keys=True))
