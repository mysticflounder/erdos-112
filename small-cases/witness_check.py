# /// script
# requires-python = ">=3.10"
# ///
"""Circulant oriented graphs on Z_N, arcs i -> i+s for s in S: largest independent
set (alpha) and largest transitive subtournament (tt).  A line (n,m) N S with
alpha < n and tt < m shows k(n,m) >= N+1."""
def params(N, S):
    S = set(S)
    assert 0 not in S and all((-s) % N not in S for s in S)
    out = [{(i+s) % N for s in S} for i in range(N)]
    adj = [out[i] | {(i-s) % N for s in S} for i in range(N)]
    def tt(c): return max((1 + tt(c & out[x]) for x in c), default=0)
    def al(c): return max((1 + al({y for y in c - adj[x] if y > x}) for x in c), default=0)
    # vertex-transitive: count sets through 0
    return 1 + al(set(range(1, N)) - adj[0]), 1 + tt(out[0])
DATA = [
 ((3,3), 8, [1,6]), ((5,3), 22, [1,4,17,10]), ((2,4), 7, [1,2,4]),
 ((3,4), 20, [2,4,5,7,11,14]),
 ((6,3), 28, [3,8,10,17,12]), ((7,3), 36, [6,8,10,11,13,15]),
 ((4,4), 39, [3,5,6,7,10,11,12,14,24,22,20]),
 ((3,5), 42, [2,4,37,6,35,34,9,31,29,14,27,26,18,20]),
]
for (n, m), N, S in DATA:
    a, t = params(N, S)
    print(f"k({n},{m}) >= {N+1}:", "ok" if a < n and t < m else "FAIL", "alpha", a, "tt", t, "S =", sorted(S))
