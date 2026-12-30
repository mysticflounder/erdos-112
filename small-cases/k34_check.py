# /// script
# requires-python = ">=3.10"
# dependencies = ["python-sat"]
# ///
"""Independent check of k(3,4) = 21 (no independent 3-set, no TT_4 on 21 vertices).

Parts of a vertex v in an oriented graph with alpha <= 2 and no TT_4:
  Out = N+(v), In = N-(v): alpha <= 2 and no TT_3   (at most 8 vertices each)
  Non = non-neighbours     : a TT_4-free tournament (at most 7 vertices)
Inside each part we may fix one representative of the isomorphism type.

Case split for 21 vertices.  Every vertex has d+, d- <= 8, at most 7 non-neighbours,
so d+ + d- >= 13.  Reversing all arcs keeps both conditions.
  (I)  some vertex has d+ = 8 or d- = 8: after reversal d+(v) = 8, and
       (d-, non) is one of (5,7), (6,6), (7,5), (8,4).
  (II) all d+, d- <= 7.  Then (d+, d-) is (7,7), (7,6) or (6,7) at every vertex.
       As sum d+ = sum d-, the last two occur equally often.  21 is odd, so some
       vertex v has d+ = d- = 7 and 6 non-neighbours.
Symmetry breaking: lexicographic constraints from the automorphisms of the parts.
usage: k34_check.py [shard nshards [first]] ;  k34_check.py validate
"""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

def bad_tt(rel, S, m):
    def ext(c, need):
        if need == 0: return True
        return any(ext([y for y in c if rel[x][y] == 1], need-1) for x in c)
    return ext(S, m)

def bad_ind(rel, S, n):
    return any(all(rel[i][j] == 0 for i, j in itertools.combinations(T, 2)) for T in itertools.combinations(S, n))

def canon(rel, k):
    col = [0]*k
    for _ in range(3):
        sig = [(col[i], tuple(sorted((rel[i][j], col[j]) for j in range(k) if j != i))) for i in range(k)]
        ranks = {s: r for r, s in enumerate(sorted(set(sig)))}
        col = [ranks[s] for s in sig]
    classes = [[i for i in range(k) if col[i] == c] for c in range(max(col, default=-1)+1)]
    best = None
    for ps in itertools.product(*[itertools.permutations(c) for c in classes]):
        p = [x for q in ps for x in q]
        w = tuple(rel[p[i]][p[j]] for i in range(k) for j in range(i))
        if best is None or w < best: best = w
    return (tuple(len(c) for c in classes), best)

def types(n, m, kmax):
    out = {0: [[]]}; cur = [[]]
    for k in range(1, kmax+1):
        seen = {}
        for r in cur:
            for vec in itertools.product((-1, 0, 1), repeat=k-1):
                R = [row + [-vec[i]] for i, row in enumerate(r)] + [list(vec) + [0]]
                if bad_ind(R, range(k), n) or bad_tt(R, list(range(k)), m): continue
                seen.setdefault(canon(R, k), R)
        cur = list(seen.values()); out[k] = cur
        if not cur: break
    return out

def auts(R):
    k = len(R); res = []
    def go(p):
        i = len(p)
        if i == k: res.append(tuple(p)); return
        for x in range(k):
            if x not in p and all(R[x][p[j]] == R[i][j] for j in range(i)): go(p+[x])
    go([]); return res

def solve(n, m, parts, dmin, dmax, nonmax, symbreak=True):
    sizes = [len(p) for p in parts]; N = 1+sum(sizes)
    off = [1, 1+sizes[0], 1+sizes[0]+sizes[1]]
    fixed = {}
    def fix(i, j, r): fixed[i, j] = r; fixed[j, i] = -r
    for q, r in enumerate((1, -1, 0)):
        for i in range(sizes[q]): fix(0, off[q]+i, r)
    for o, p in zip(off, parts):
        for i in range(len(p)):
            for j in range(i): fix(o+i, o+j, p[i][j])
    s = Cadical153(); s.add_clause([1]); top = 1; var = {}
    for i in range(N):
        for j in range(i):
            if (i, j) not in fixed:
                var[i, j], var[j, i] = top+1, top+2; top += 2
                s.add_clause([-var[i, j], -var[j, i]])
    A = [[(1 if fixed[i, j] == 1 else -1) if (i, j) in fixed else var.get((i, j), -1) for j in range(N)] for i in range(N)]
    for T in itertools.combinations(range(N), n):
        s.add_clause([l for i, j in itertools.combinations(T, 2) for l in (A[i][j], A[j][i])])
    def tt(pref, cl):
        if len(pref) == m: s.add_clause(cl); return
        for x in range(N):
            if x in pref: continue
            ls = [A[p][x] for p in pref]
            if -1 in ls: continue
            tt(pref+[x], cl+[-l for l in ls if l != 1])
    tt([], [])
    def card(lits, lo, hi):          # lo <= #true <= hi
        nonlocal top
        c = sum(1 for l in lits if l == 1); v = [l for l in lits if abs(l) != 1]
        for up, b in ((True, hi-c), (False, lo-c)):
            if not up and b <= 0: continue
            if up and b >= len(v): continue
            if b < 0 or b > len(v): s.add_clause([-1]); continue
            e = (CardEnc.atmost if up else CardEnc.atleast)(lits=v, bound=b, top_id=top, encoding=EncType.seqcounter)
            top = max(top, e.nv)
            for cl in e.clauses: s.add_clause(cl)
    for x in range(N):
        card([A[x][y] for y in range(N) if y != x], dmin, dmax)
        card([A[y][x] for y in range(N) if y != x], dmin, dmax)
        card([A[x][y] for y in range(N) if y != x] + [A[y][x] for y in range(N) if y != x], N-1-nonmax, 2*dmax)
    if symbreak:
        cells = sorted(var, key=lambda c: (min(c), max(c), c[0] > c[1]))
        G = [auts(p) for p in parts]
        for g in itertools.product(*G):
            perm = {0: 0}
            for o, p in zip(off, g):
                for i, x in enumerate(p): perm[o+i] = o+x
            if all(perm[x] == x for x in perm): continue
            # X <=_lex X∘g on the first cells
            eq = None; cnt = 0
            for (i, j) in cells:
                a, b = var[i, j], var[perm[i], perm[j]]
                if a == b: continue
                pre = [] if eq is None else [-eq]
                s.add_clause(pre + [-a, b])
                top += 1; ne = top
                s.add_clause(pre + [a, b, ne]); s.add_clause(pre + [-a, -b, ne])
                eq = ne; cnt += 1
                if cnt >= 24: break
    r = s.solve(); w = None
    if r:
        M = set(x for x in s.get_model() if x > 0)
        w = [[1 if A[i][j] in M else -1 if A[j][i] in M else 0 for j in range(N)] for i in range(N)]
        assert not bad_ind(w, range(N), n) and not bad_tt(w, list(range(N)), m)
    s.delete(); return r, w

if __name__ == "__main__":
    A = types(3, 3, 9); B = types(2, 4, 8); t0 = time.time()
    if sys.argv[1:] == ["validate"]:
        # known graph on 20 vertices: circulant S; every vertex has d+ = d- = 6, 7 non-neighbours.
        S = {2, 4, 5, 7, 11, 14}; N = 20
        rel = [[1 if (j-i) % N in S else -1 if (i-j) % N in S else 0 for j in range(N)] for i in range(N)]
        P = [[y for y in range(N) if y and rel[0][y] == r] for r in (1, -1, 0)]
        parts = []
        for q, T in zip(P, (A, A, B)):
            R = [[rel[x][y] for y in q] for x in q]
            parts.append(next(t for t in T[len(q)] if canon(t, len(q)) == canon(R, len(q))))
        for sb in (False, True):
            print("N=20 witness type, symbreak", sb, "->", solve(3, 4, parts, 5, 8, 7, sb)[0], round(time.time()-t0), "s", flush=True)
        sys.exit()
    first = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    sh, ns = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (0, 1)
    cases = [(8, b, 20-8-b, p, q, r) for b in (8, 7, 6, 5) for p in range(len(A[8])) for q in range(len(A[b])) for r in range(len(B[12-b]))]
    cases += [(7, 7, 6, p, q, r) for p in range(len(A[7])) for q in range(len(A[7])) for r in range(len(B[6]))]
    print("cases", len(cases), flush=True)
    for h, (a, b, c, p, q, r) in enumerate(cases):
        if h < first or h % ns != sh: continue
        lo, hi = (5, 8) if a == 8 else (6, 7)
        res, w = solve(3, 4, [A[a][p], A[b][q], B[c][r]], lo, hi, 7)
        print(h, (a, b, c, p, q, r), "SAT" if res else "UNSAT", round(time.time()-t0), "s", w or "", flush=True)
