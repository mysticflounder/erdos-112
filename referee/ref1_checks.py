# /// script
# requires-python = ">=3.10"
# dependencies = ["mpmath"]
# ///
"""Referee checks for proof.md: constants of Theorem 4 and Section 5 on a grid,
Lemma 2 exactly, Lemmas 0, 1, 3, 4 on random oriented graphs, Sawin's constant."""
import random, itertools
from fractions import Fraction as F
from math import comb, log, exp, sqrt
from mpmath import mp, mpf, log as L, exp as E, sqrt as S
mp.dps = 60
bad = []
def ck(name, ok):
    if not ok: bad.append(name); print("FAIL", name)

# ---- Theorem 4 constants
C = 4*mpf(3)**mpf(1.5); beta = mpf(3)**-12
ck("64C^2", abs(64*C**2-27648) < 1e-40); ck("160C^2", abs(160*C**2-69120) < 1e-40)
for mu in [mpf(2)**10*27*mpf(10)**e for e in (0, 1, 3, 8, 20)]:
    for q in [mpf(1)/3, mpf(1), mpf("0.1"), mpf(10)**-3, mpf(10)**-12]:
        eta = q/mu**2; l0 = (mu*L(1/eta)/(8*C))**2; t = mu**5/q**2; k = mpf(2)**13*27/mu**2
        ck("eta<1/5", eta < mpf(1)/5); ck("l0", l0 > 10**6); ck("N2", l0/eta <= t)
        B = 2*t/l0*L(5/eta)
        ck("B", B <= mpf(2)**12*27*t/(mu**2*L(1/eta))*(1+mpf(10)**-40) and B <= t)
        ck("Y", k*t-2*t/mu**2-B*L(1/eta) >= 0)
        eps0 = beta/3*E(-C*S(l0+1))
        ck("eps0", L(1/eps0) <= mu*L(1/eta)/4)
        ck("sum", C*mpf(10)/9*3*3*t/S(l0)*L(5/eta) <= 3*t)
        ck("X", 3*mu*t*L(mu**2/q) - 6*t*L(1/eps0) - 3*t > L(3*t)+1)
        ck("14", S(5*t/eta) <= 3*t/S(l0))
for i in range(0, 2001):
    x = mpf(i)/1000
    ck("log1p", L(1+x) >= x/2)
    if x <= 0.5: ck("1-3x/4", 1-3*x/4 >= E(-x))
ck("geom", 3**3*3*beta*(3*mpf(3)**1.5*3+1) <= mpf(1)/2)
# ---- Section 5
def H(r): return -r*L(r)-(1-r)*L(1-r)
for th in [mpf(1)/2, mpf(1)/3, mpf("0.1"), mpf("0.01"), mpf(10)**-6]:
    tau = mpf(2)**-50*th**6; ep = th**3*tau/64; mu = mpf(2)**11/(th*S(tau)); de = mpf(2)**-110*th**16
    ka = mpf(2)**13*27/mu**2; r_ = mpf(10)**-40
    ck("mu", abs(mu/(mpf(2)**36/th**4)-1) < r_); ck("de", abs(de/(th**4*tau**2/1024)-1) < r_)
    ck("8d/e", abs(8*de/ep/(th*tau/2)-1) < r_); ck("muT", mu >= 2**10*27); ck("eps", ep <= th/16)
    ck("kappa", ka <= th**2*tau/8); ck("2de", 2*de < th**2*tau**2/4)
    ck("exponent", ka+8*ep/th-th**2*tau/2 <= -th**2*tau/4)
    for lam in [mpf(i)/50 for i in range(51)]:
        rho = th+(1-2*th)*lam; p = [rho, (1-rho)/2, (1-rho)/2]; q = min(p)-2*ep
        ck("q", q >= th/4)
        for pi in p: ck("ratio", L(pi/(pi-2*ep)) <= 8*ep/th)
        lw = H(rho)+(1-rho)*L(2)-th*tau*L(2/th)-2*de        # log|W| / s, using j<=theta*tau*s
        ck("W", lw >= th); ck("Xsize", 3*mu*2*tau*L(mu**2/q) <= lw)
# ---- Lemma 2, exact left factor
LL = lambda a, b: 2**b*comb(a+b, a)
for s in range(2, 26):
    for a in range(1, s):
        rho = F(a, s); p1, p2 = rho, (1-rho)/2
        ck("L2b", LL(a, s-a)*p1**a*p2**(s-a) >= F(1, s+1))
        for A in range(0, 14):
            for B_ in range(0, 14):
                if A+B_ == 0: continue
                ck("L2a", float(LL(A, B_)*p1**A*p2**B_) <= exp(-2*float(A-rho*(A+B_))**2/(A+B_))*(1+1e-12))
# ---- random oriented graphs
def rnd(n, pn, bias):
    r = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            if random.random() >= pn:
                r[i][j] = 1 if random.random() < bias else -1; r[j][i] = -r[i][j]
    return r
def Nb(r, x, i): return {y for y in range(len(r)) if y != x and r[x][y] == {1: 0, 2: 1, 3: -1}[i]}
def al(r, c): return max((1+al(r, {y for y in c if y > x and r[x][y] == 0}) for x in c), default=0)
def tt(r, c): return max((1+tt(r, {y for y in c if r[x][y] == 1}) for x in c), default=0)
random.seed(112)
for tr in range(1500):
    n = random.randint(3, 13); r = rnd(n, random.random(), random.choice([.5, .9, .2])); V = set(range(n))
    a, b = al(r, V), tt(r, V)
    ck("L1", n < LL(a, b) or n == 0)
    M = set(V); aa = bb = 0                         # Lemma 0 with a random sequence of types
    while M:
        x = random.choice(sorted(M)); i = random.choice((1, 2, 3)); M &= Nb(r, x, i)
        aa += i == 1; bb += i != 1
        ck("L0", a >= aa+al(r, M) and b >= bb+tt(r, M))
    A_, B_ = a+random.randint(0, 2), b+random.randint(0, 2); s = A_+B_   # Lemma 4
    p = {1: F(A_, s), 2: F(B_, 2*s), 3: F(B_, 2*s)}; e = F(random.randint(1, 40), 40)
    W = set(V); j = aa = bb = 0
    while True:
        v = next(((w, i) for w in W for i in p if len(Nb(r, w, i) & W) < (p[i]-e)*len(W)-1), None)
        if v is None: break
        w, i = v; i2 = next((k for k in p if k != i and len(Nb(r, w, k) & W) > (p[k]+e/2)*len(W)), None)
        ck("L4 step", i2 is not None)
        W &= Nb(r, w, i2); j += 1; aa += i2 == 1; bb += i2 != 1
    ck("L4.2", len(W) >= (1+e/2)**j*p[1]**aa*p[2]**bb*n and len(W) > 0)
    ck("L4.4", (1+e/2)**j*n < p[1]**-A_*p[2]**-B_)
    # Lemma 3: inner product identity and the two inclusions, non-symmetric relations
    X = set(random.sample(range(n), random.randint(1, n))); Y = {i: set(random.sample(range(n), random.randint(1, n))) for i in p}
    d = {i: min(len(Nb(r, x, i) & Y[i]) for x in X) for i in p}
    for i in p:
        if d[i] == 0: continue
        Sx = {x: set(random.sample(sorted(Nb(r, x, i) & Y[i]), d[i])) for x in X}; m = len(Y[i]); pi = F(d[i], m)
        for x in X:
            for y in X:
                ip = sum(((v in Sx[x])-pi)*((v in Sx[y])-pi) for v in Y[i])
                ck("L3 ip", ip == len(Sx[x] & Sx[y])-pi**2*m); ck("L3 inc", Sx[x] & Sx[y] <= Nb(r, y, i) & Sx[x])
# ---- Prop. 3
p = mpf("0.454997"); l2 = lambda x: L(x)/L(2)
g = lambda p: -(4*l2(1-p)-l2(p))*l2(p)/(8*l2(1-p))
print("Sawin constant", mp.nstr(g(p), 12), " 2^(1/2+c) =", mp.nstr(2**(g(p)+mpf(1)/2), 12), " max over grid", mp.nstr(max(g(mpf(i)/10**5) for i in range(44000, 47000)), 12))
print("delta(1/2)=2^-126; failures:", len(bad), sorted(set(bad)))
# The stated constant 0.383796 is above the maximum over p, so this check is expected to fail:
print("Sawin exponent at p=0.454997 >= 0.383796 (used in Section 6):", bool(g(p) >= mpf("0.383796")))
