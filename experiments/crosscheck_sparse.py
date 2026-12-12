"""Recheck the finite polynomial examples independently with SymPy."""
from math import gcd
from sympy import Poly, QQ, symbols

from sparse_cuts import sylvester
from verify import require


def crosscheck():
    x = symbols("x")
    binomials = resultants = 0
    for e,b in ((1,0),(3,1),(7,1),(9,2),(11,1),(13,1),(27,3),(81,4),(243,5)):
        for j in range(1,10):
            for rho in range(j):
                g = [e]+[0]*(j-1)+[10**rho]
                G = Poly.from_list(g[::-1], x, domain=QQ)
                d = gcd(b,j,rho)
                require(G.is_irreducible == (d & (d-1) == 0), ('irreducibility',G))
                binomials += 1
                for h in ([1]+[0]*(j-1)+[-1], [i+1 for i in range(j+1)],
                          [-3]*j+[2], [2*c for c in g]):
                    H = Poly.from_list(h[::-1], x, domain=QQ)
                    require(abs(G.resultant(H)) == abs(sylvester(g,h)), ('resultant',G,H))
                    resultants += 1
    print(binomials, 'binomial tests and',resultants,'absolute resultants agree')


if __name__ == '__main__':
    crosscheck()
