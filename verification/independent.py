"""Independent exact tests for the analytic KP finite conventions. Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import factorial

def poly_mul(A, B):
    out = [F(0)] * (len(A) + len(B) - 1)
    for i, x in enumerate(A):
        for j, y in enumerate(B):
            out[i + j] += x * y
    return out

def poly_eq(A, B):
    k = max(len(A), len(B))
    return A + [0]*(k-len(A)) == B + [0]*(k-len(B))

def cycles(g, S):
    todo = set(S)
    ans = []
    while todo:
        v = min(todo)
        x, k = v, 0
        while True:
            todo.remove(x)
            x, k = g[x], k+1
            if x == v:
                break
        ans.append(k)
    return ans

def expand(n, w, p, sign, A):
    # Explicit supported sum: fixed points in S count.
    out = {}
    for m in range(n+1):
        for S in combinations(range(n), m):
            for P in permutations(S):
                g = list(range(n))
                for i, j in zip(S, P, strict=True):
                    g[i] = j
                a = [F(1)]
                for i in S:
                    a[0] *= w[i]
                for k in cycles(g, S):
                    a = poly_mul(a, [p[k-1]] + [F(0)]*(k-1) + [F(sign)])
                a, g = a + [F(0)]*(n+1-len(a)), tuple(g)
                out[g] = [x+y for x, y in zip(out.get(g, [F(0)]*(n+1)), a, strict=True)]
                A[0] += 1
    # Independent moved-support splitting.
    for g, a in out.items():
        M = [i for i in range(n) if g[i] != i]
        b = [F(1)]
        for i in M:
            b[0] *= w[i]
        for i in range(n):
            if i not in M:
                b = poly_mul(b, [1+w[i]*p[0], sign*w[i]])
        for k in cycles(g, M):
            b = poly_mul(b, [p[k-1]] + [F(0)]*(k-1) + [F(sign)])
        assert poly_eq(a, b)
    return out

cases, nterms, npairs = 0, [0], 0
for n in range(1, 5):
    for j in range(4):
        # Arbitrary independent rational p_k and q_k, not Miwa-power vectors.
        p = [F((i*i+5*i*j+3*j)%11-5, (i+2)*(j+1)) for i in range(2*n)]
        q = [F((7*i*i+i*j+1)%13-6, i+j+1) for i in range(2*n)]
        w = [F((-1)**(i+j)*(2*i+1), i+j+1) for i in range(n)]
        E = [F(1)]
        for k in range(1, 2*n):
            E.append(sum((p[h-1]-q[h-1])*E[k-h] for h in range(1, k+1))/k)
        X = expand(n, w, p, -1, nterms)
        Y = expand(n, w, q, 1, nterms)
        residues = {}
        for g, a in X.items():
            for h, b in Y.items():
                r = sum(c*e for c, e in zip(poly_mul(a, b)[1:], E, strict=True))
                gh = tuple(g[i] for i in h)
                residues[gh] = residues.get(gh, 0) + r
                npairs += 1
        assert all(r == 0 for r in residues.values())
        cases += 1
print(f"Hirota: {cases} rational cases, {nterms[0]} supported terms, {npairs} pairs, all residues zero")

def det(A):
    B = [list(r) for r in A]
    out = F(1)
    for j in range(len(B)):
        i = next((i for i in range(j, len(B)) if B[i][j]), None)
        if i is None:
            return F(0)
        if i != j:
            out = -out
            B[j], B[i] = B[i], B[j]
        t = B[j][j]
        out *= t
        for i in range(j+1, len(B)):
            k = B[i][j] / t
            for l in range(j, len(B)):
                B[i][l] -= k * B[j][l]
    return out

cases = 0
for d in range(1, 7):
    na = d+2  # Deliberately rectangular: more arms than legs.
    H = [[F(((a+5)*(b+1)**2+3*(a+b)**2+2*a)%23-11, a+b+1)
          for b in range(d)] for a in range(na)]
    for u in (F(-5, 3), F(0), F(3, 11), F(8, 7)):
        def h(k):
            return u**k/factorial(k) if k>=0 else F(0)
        W = [[h(j-i)+sum(H[a][d-1-j]*h(a+d-i) for a in range(na))
              for j in range(d)] for i in range(d)]
        C = [[(-1)**b*u**(a+b+1)/((a+b+1)*factorial(a)*factorial(b))
              for a in range(na)] for b in range(d)]
        for b in range(d):
            for a in range(na):
                assert sum((-1)**j*h(j)*h(a+b+1-j) for j in range(b+1)) == C[b][a]
        D = [[F(i == j) + sum(C[i][a]*H[a][j] for a in range(na))
              for j in range(d)] for i in range(d)]
        assert det(D) == det(W)
        cases += 1
print(f"Wronskian: {cases} rational rectangular graph cases, hook and reversal identities exact")
