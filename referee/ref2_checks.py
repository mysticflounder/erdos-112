# /// script
# requires-python = ">=3.10"
# dependencies = ["mpmath"]
# ///
"""Second referee, separate checks for proof.md (problem 112)."""
import random
from fractions import Fraction as F
from math import comb, factorial
from mpmath import iv, mp, mpf
iv.dps = 200; mp.dps = 200
fails = {}
def ck(tag, ok):
    a = fails.setdefault(tag, [0, 0]); a[0] += 1; a[1] += (not ok)
def lo(x): return mpf(x.a)
def hi(x): return mpf(x.b)
I = iv.mpf
def le(x, y): return hi(x) <= lo(y)      # certified x <= y
# --- (A) Lemma A proof constants, r = 3
c = 3*I(3)**I('1.5'); C = 4*I(3)**I('1.5'); beta = I(3)**-12
ck("A:C>=c+1", le(c+1, C)); ck("A:sqrt(3r)*r<=c", le(iv.sqrt(I(9))*3, c))
ck("A:final", le(27*3*beta*(3*c+1), I('0.5'))); ck("A:1-beta>1/2", le(I('0.5'), 1-beta))
# f <= -1 off the quadrant and f <= 3^r r exp(sum sqrt(x+3r)) on it
def cosh_s(x): return mp.cosh(mp.sqrt(x)) if x >= 0 else mp.cos(mp.sqrt(-x))
def f(x):
    t = mpf(0)
    for j in range(3):
        u = x[j]
        for i in range(3):
            if i != j: u *= 2+cosh_s(x[i])
        t += u
    return t
random.seed(2)
for _ in range(4000):
    x = [mpf(random.choice([random.uniform(-9, 0), random.uniform(-60, 5), random.uniform(0, 300), -9])) for _ in range(3)]
    v = f(x)
    if min(x) >= -9: ck("A:f upper", v <= 81*mp.exp(sum(mp.sqrt(y+9) for y in x)))
    else: ck("A:f<=-1", v <= -1+mpf(10)**-30)
# --- (B) Theorem 4: certified inequalities on a grid, worst case t = mu^5/q^2 and larger
for e in range(0, 13):
  for me in (1, 2, 10, 1000):
    mu = I(27648*me)
    for q in (I(10)**-e, I(10)**-e/3):
        eta = q/mu**2; lg = iv.log(1/eta); l0 = (mu*lg/(8*C))**2
        ck("B:eta", le(eta, I('0.2'))); ck("B:l0", le(I(10)**6, l0))
        for tm in (1, 7, 10**6):
            t = tm*mu**5/q**2
            ck("B:N2", le(l0/eta, t))
            Bb = 2*t/l0*iv.log(5/eta)
            ck("B:(3)", le(Bb, 4*t/l0*lg) and le(4*t/l0*lg, 110592*t/(mu**2*lg)*(1+I(10)**-30)) and le(110592*t/(mu**2*lg), t))
            ck("B:Y exponent", le(I(0), (I(2)**13*27-I(2)**12*27-2)*t/mu**2))
            ck("B:p^B", le(4*t/l0*lg*lg, 110592*t/mu**2*(1+I(10)**-30)))
            ck("B:eps0", le(13*iv.log(I(3))+C*iv.sqrt(l0+1), mu*lg/4))
            ck("B:sum>2t", le(iv.sqrt(5*t/eta), 3*t/iv.sqrt(l0)))
            ck("B:sum", le(C*(I(10)/9)*3*(6*t/iv.sqrt(l0))*lg, 3*t))
            ck("B:|X|>0", le(3*t+iv.log(3*t)+1, 3*mu*t*lg/2))
        ck("B:4(1+eta)<=5", le(4*(1+eta), I(5)))
        # density loss: p_i - 3eta/4 >= p_i(1-3/(4mu^2)) for p_i>=q
        for p in (q, (1+q)/2, I(1)): ck("B:pi", le(p*(1-I(3)/(4*mu**2)), (p-3*eta/4)*(1+I(10)**-35)) )
# --- (C) Section 5 on a (theta, rho) grid. Quantities per s; o(s) terms excluded by hypothesis
for k in range(0, 41):
    th = I(1)/2*I('0.7')**k
    tau = I(2)**-50*th**6; ep = th**3*tau/64; mu = I(2)**11/(th*iv.sqrt(tau)); de = th**4*tau**2/1024; ka = I(2)**13*27/mu**2
    ck("C:mu>=", le(I(27648), mu)); one = 1+I(10)**-35
    ck("C:delta", le(de, I(2)**-110*th**16*one) and le(I(2)**-110*th**16, de*one))
    ck("C:(5)", le(8*de/ep, th*tau/2*one))
    ck("C:exponent", le(ka+8*ep/th-th**2*tau/2, -th**2*tau/4*(1-I(10)**-30)))
    ck("C:final", le(2*de, th**2*tau**2/4))
    for l in range(0, 21):
        rho = th+(1-2*th)*l/20; r2 = 1-rho; P = [rho, r2/2, r2/2]
        logP = -rho*iv.log(rho)-r2*iv.log(r2/2)
        ck("C:logP", le(2*th*iv.log(I(2))*(1-I(10)**-30), logP))
        for p in P:
            ck("C:q", le(th/4, p-2*ep)); ck("C:ratio", le(iv.log(p/(p-2*ep)), 8*ep/th))
        logW = logP-(th*tau)*iv.log(2/th)-2*de
        ck("C:(6)", le(th, logW))
        ck("C:Xsize", le(6*mu*tau*iv.log(4*mu**2/th), logW))
# --- (D) exact identities in Section 5: A - rho(A+B), P(A,B)
for _ in range(3000):
    a, b = random.randint(1, 60), random.randint(1, 60); s = a+b; rho = F(a, s); p = [None, rho, (1-rho)/2, (1-rho)/2]
    a1, b1, t = random.randint(0, 20), random.randint(0, 20), random.randint(1, 20)
    for i in (1, 2, 3):
        A, B = (a-a1-t, b-b1) if i == 1 else (a-a1, b-b1-t)
        rhs = -(1-rho)*(a1+t)+rho*b1 if i == 1 else -(1-rho)*a1+rho*(b1+t)
        ck("D:shift", A-rho*(A+B) == rhs)
        ck("D:P", p[1]**-A*p[2]**-B == p[i]**t*p[1]**a1*p[2]**b1*p[1]**-a*p[2]**-b)
# --- (E) random oriented graphs, bitmask code
def rnd(n, pn, bias):
    N = {1: [0]*n, 2: [0]*n, 3: [0]*n}
    for i in range(n):
        for j in range(i):
            if random.random() < pn: N[1][i] |= 1 << j; N[1][j] |= 1 << i
            else:
                u, v = (i, j) if random.random() < bias else (j, i)
                N[2][u] |= 1 << v; N[3][v] |= 1 << u
    return N
def bits(m):
    while m: x = (m & -m).bit_length()-1; yield x; m &= m-1
def alpha(N, m):
    best = 0
    while m: x = (m & -m).bit_length()-1; m &= m-1; best = max(best, 1+alpha(N, m & N[1][x]))
    return best
def tt(N, m): return max((1+tt(N, m & N[2][x]) for x in bits(m)), default=0)
L = lambda a, b: 2**b*comb(a+b, a)
pc = int.bit_count
for tr in range(1200):
    n = random.randint(2, 14); N = rnd(n, random.random(), random.choice([.5, .8, 1.])); V = (1 << n)-1
    a, b = alpha(N, V), tt(N, V); ck("E:Lemma1", n < L(a, b))
    M = V; a1 = b1 = 0
    while M:                                        # Lemma 0
        x = random.choice(list(bits(M))); i = random.randint(1, 3); M2 = M & N[i][x]
        a1 += i == 1; b1 += i != 1; M = M2
        ck("E:Lemma0", a >= a1+alpha(N, M) and b >= b1+tt(N, M))
    # Lemma 4, all violators allowed at random
    s = a+b; rho = F(a, s); p = [None, rho, (1-rho)/2, (1-rho)/2]; ep = F(random.randint(1, 60), 60); W = V; j = a1 = b1 = 0
    while True:
        bad = [(w, i) for w in bits(W) for i in (1, 2, 3) if pc(N[i][w] & W) < (p[i]-ep)*pc(W)-1]
        if not bad: break
        w, i = random.choice(bad); ch = [h for h in (1, 2, 3) if h != i and pc(N[h][w] & W) > (p[h]+ep/2)*pc(W)]
        ck("E:L4 step", bool(ch)); h = random.choice(ch); W &= N[h][w]; j += 1; a1 += h == 1; b1 += h != 1
    ck("E:L4.2", W != 0 and pc(W) >= (1+ep/2)**j*p[1]**a1*p[2]**b1*n); ck("E:L4.4", (1+ep/2)**j*n < p[1]**-a*p[2]**-b)
# --- (F) the algorithm of Theorem 4 with free choice of (x, l, lambda): book property and (1)
runs = 0
for tr in range(1500):
    n = random.randint(12, 60); N = rnd(n, random.uniform(.2, .5), .5); V = (1 << n)-1
    X = V if random.random() < .5 else sum(1 << i for i in range(n) if random.random() < .7) or V
    Y = [0]+[V if random.random() < .5 else (sum(1 << i for i in range(n) if random.random() < .7) or V) for _ in range(3)]
    t = random.randint(2, 6); eta = F(1, random.randint(6, 40))
    pi = lambda i: min(F(pc(N[i][x] & Y[i]), pc(Y[i])) for x in bits(X))
    p = [0]+[pi(i) for i in (1, 2, 3)]
    if min(p[1:]) <= eta: continue
    T = {1: [], 2: [], 3: []}; prod = [0, F(1), F(1), F(1)]; size = [0]+[F(pc(Y[i])) for i in (1, 2, 3)]
    while X and max(map(len, T.values())) < t:
        P = [0]+[pi(i) for i in (1, 2, 3)]; ck("F:pi>0", min(P[1:]) > 0)
        al = [0]+[(P[i]-p[i]+eta)/t for i in (1, 2, 3)]; ck("F:alpha>0", min(al[1:]) > 0)
        Sx = {i: {y: sum(1 << v for v in random.sample(list(bits(N[i][y] & Y[i])), int(P[i]*pc(Y[i])))) for y in bits(X)} for i in (1, 2, 3)}
        x = random.choice(list(bits(X))); l = random.randint(1, 3)
        def ip(i, y): return (pc(Sx[i][x] & Sx[i][y])-P[i]**2*pc(Y[i]))/(al[i]*P[i]*pc(Y[i]))
        good = [y for y in bits(X) if all(ip(i, y) >= -1 for i in (1, 2, 3))]; ck("F:x good", x in good)
        lam = random.choice([ip(l, y) for y in good]); X1 = sum(1 << y for y in good if ip(l, y) >= lam)
        Y1 = [0]+[Sx[i][x] for i in (1, 2, 3)]
        for y in bits(X1):
            for i in (1, 2, 3): ck("F:L3.2", pc(N[i][y] & Y1[i]) >= (P[i]-al[i])*pc(Y1[i]))
            ck("F:L3.3", pc(N[l][y] & Y1[l]) >= (P[l]+lam*al[l])*pc(Y1[l]))
        if lam > 0 and random.random() < .7: X = X1; Y[l] = Y1[l]; prod[l] *= 1+lam/t
        else:
            j = max((1, 2, 3), key=lambda j: pc(N[j][x] & X1)); X2 = N[j][x] & X1; ck("F:third", 3*pc(X2) >= pc(X1)-1)
            X = X2; Y[j] = Y1[j]; T[j].append(x)
        for i in (1, 2, 3):
            ck("F:book", all(T[i][v] in list(bits(N[i][T[i][u]])) for u in range(len(T[i])) for v in range(u+1, len(T[i]))) and all(Y[i] & ~N[i][u] == 0 and X & ~N[i][u] == 0 for u in T[i]) and Y[i] != 0)
            if X: ck("F:(1)", pi(i)-p[i]+eta >= eta/4*prod[i])
    runs += 1
print("algorithm runs", runs)
# --- (G) Proposition 3
import itertools
for (n, m, k) in ((2, 3, 4), (2, 4, 8), (2, 5, 14), (2, 6, 28), (3, 3, 9), (4, 3, 15), (5, 3, 23)):   # known values
    best = 0
    graphs = [(n-1, {(i, j) for i in range(n-1) for j in range(n-1) if i != j})]
    if n == 3: graphs.append((5, {(i, j) for i in range(5) for j in range(5) if (i-j) % 5 in (1, 4)}))
    if n == 4: graphs.append((8, {(i, j) for i in range(8) for j in range(8) if (i-j) % 8 in (1, 7, 2, 6)}))
    for q, E in graphs:
        if any(all((x, y) in E for x, y in itertools.combinations(S, 2)) for S in itertools.combinations(range(q), n)): continue
        c0 = F(sum(all((x, y) not in E for x, y in itertools.combinations(S, 2)) for S in itertools.product(range(q), repeat=m)), q**m)
        best = max(best, float(c0)**(-1/m)*2**((m-1)/2))
    ck("G:lower<=k", best <= k); ck("G:k<=L", k <= L(n-1, m-1))
# exact law on 3 vertices: P(D[S] transitive) = c * m!/2^C(m,2) and number of transitive tournaments
for m in (2, 3, 4):
    pr = list(itertools.combinations(range(m), 2)); cnt = 0
    for o in itertools.product((0, 1), repeat=len(pr)):
        d = [0]*m
        for (x, y), z in zip(pr, o): d[x if z else y] += 1
        cnt += sorted(d) == list(range(m))
    ck("G:m!", cnt == factorial(m))
p = I('0.454997'); u = -iv.log(p)/iv.log(I(2)); v = -iv.log(1-p)/iv.log(I(2))
ck("G:u", lo(u) > mpf('1.136071') and hi(u) < mpf('1.136072')); ck("G:v", lo(v) > mpf('0.8756639') and hi(v) < mpf('0.8756640'))
g = lambda u, v: u/2-u**2/(8*v)
gl = g(I('1.136071'), I('0.8756639')); ck("G:g low", lo(gl) > mpf('0.38379567')); ck("G:u<2v", hi(u) < 2*lo(v))
print("g in", g(u, v), " log2(1.845) in", iv.log(I('1.845'))/iv.log(I(2)))
ck("G:1.845", hi(iv.log(I('1.845'))/iv.log(I(2))) < mpf('0.88363'))
# Sawin Lemma 2, direct evaluation of the union bound at s=t=n (floating point, log2)
from math import log2, lgamma, log
def l2st(n):
    # log2 of max_k S(n,k) M^{k-n}(1-p)^{k(k-1)/2} without the s! factor; M=p^{-n/2}
    pp = .454997
    return max((k-n)*(-n/2*log2(pp))+k*(k-1)/2*log2(1-pp) for k in range(1, n+1))
for n in (100, 1000, 10000): print("n", n, "-log2(num)/n^2 =", -l2st(n)/n**2)
print({k: v for k, v in fails.items() if v[1]} or "no failures", "| checks:", sum(v[0] for v in fails.values()), "| tags:", len(fails))
