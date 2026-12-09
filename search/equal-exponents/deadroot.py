"""Dead-root pipeline for a prime r = 2*beta + 1 whose own forced graph dies out (first cases r = 223, 227).

Z-lemma. Let h (the hub) be a prime = 1 (mod r), h != p, whose forced reach gives |T| >= 2*beta + 1 (known
T-vertices plus phantom cofactors minus 1), every vertex = 1 (mod 4) of that reach other than h passing the deep
kill. Then h is not in S. Let Z be h with its backward closure: z joins Z when Phi_r(z) has a prime factor already
in Z and z != p (z not = 1 mod r, or z = 3 mod 4, or z passes the deep kill). No element of Z lies in S or equals
p: if z were in S, a factor z' in Z of Phi_r(z) = sigma(z^(2beta)) would divide sigma(N) = 2N, so z' would be in
S or be p. Hence no prime q of S has a prime factor of Phi_r(q) in Z, and W (the primes of S outside {r} and
1 mod r, at most Y of them) avoids every odd prime u with z | Phi_r(u) for some z in Z. W can then supply at most
the product of u/(u-1) over the Y least odd primes u != r, u != 1 (mod r) left; if that is <= R, no odd perfect
number has this shape.

Search: certify a hub (smallest T-primes first), then grow the closure by expanding small candidates u and small
T-primes t (each adds to Z if its forced graph reaches Z), cheapest-impact first, until the bound is <= R.
"""
import sys, json, time, math
sys.path.insert(0, "families")
import numpy as np, flint
import famlib2, famlib3, deepkill, phantom
from fractions import Fraction

pari = famlib3.pari
MR_LIMIT = 3317044064679887385961981
TIERS = (0, 40, 52)  # 0: sieve over the primes = 1 (mod r) below 1e8 only; then ECM at 40 and 52 bits


def pratt_cert(n, certs, depth=0):
    if n < MR_LIMIT or n in certs:
        return True
    if depth > 20:
        return False
    m = n - 1
    fac = []
    for q, e in flint.fmpz(m).factor_smooth(bits=64):
        q, e = int(q), int(e)
        if not pari.isprime(q):
            return False
        if q >= MR_LIMIT and not pratt_cert(q, certs, depth + 1):
            return False
        fac.append((q, e))
    prod = 1
    for q, e in fac:
        prod *= q ** e
    if prod != m:
        return False
    for a in range(2, 2000):
        if pow(a, m, n) == 1 and all(pow(a, m // q, n) != 1 for q, _ in fac):
            certs[n] = {"a": a, "f": [[q, e] for q, e in fac]}
            return True
    return False


class Graph:
    def __init__(self, r, B0=5 * 10**4, max_digits=2500):
        self.r, self.beta, self.B0, self.max_digits = r, (r - 1) // 2, B0, max_digits
        self.need = 2 * self.beta + 1
        self.Y = deepkill.yamada(self.beta)
        P = famlib2.primes_upto(10**8)
        self.C = P[(P % r == 1)]
        del P
        self.f = {k: f"certs/r{r}_{k}.json" for k in ("children", "effort", "pratt", "notp")}
        self.kids, self.eff, self.pratt, self.notp = (self._load(k) for k in ("children", "effort", "pratt", "notp"))
        self.xmin = deepkill.pmin(r)
        self.ws = [w for w in deepkill.wlist(r, B0)]
        self.R = 2 / (Fraction(self.xmin, self.xmin - 1) * Fraction(r, r - 1) * deepkill.BT(r))

    def _load(self, k):
        try:
            return {int(a): b for a, b in json.load(open(self.f[k])).items()}
        except Exception:
            return {}

    def save(self):
        for k, d in (("children", self.kids), ("effort", self.eff), ("pratt", self.pratt), ("notp", self.notp)):
            json.dump({str(a): b for a, b in d.items()}, open(self.f[k], "w"))

    def expand(self, q, bits):
        r = self.r
        hits = set(self.kids.get(q, []))
        if q not in self.kids:
            x = famlib3.q_mod(q, self.C)
            ok = (x != 0) & (x != 1)
            hits |= set(int(t) for t in self.C[ok & (famlib3.vpow(x, r, self.C) == 1)].tolist())
            self.eff.setdefault(q, 0)
        if bits > 0:
            if (r - 1) * math.log10(q) <= self.max_digits:
                v = int(pari.polcyclo(r, q))
                for l in sorted(hits) + [r]:
                    while v % l == 0:
                        v //= l
                if v > 1:
                    for pr, e in flint.fmpz(v).factor_smooth(bits=bits):
                        pr = int(pr)
                        if 1 < pr < 10**100 and pr % r == 1 and pari.isprime(pr) and pratt_cert(pr, self.pratt):
                            hits.add(pr)
                self.eff[q] = max(self.eff.get(q, 0), bits)
            else:
                self.eff[q] = 999
        hits.discard(q)
        self.kids[q] = sorted(hits)

    def sieve_all(self):
        """Sieve children of every prime = 1 (mod r) below 1e8 (about 1.5 ms each), stored with effort 0."""
        r = self.r
        n0 = 0
        for q in self.C.tolist():
            if q in self.kids:
                continue
            x = np.int64(q) % self.C
            ok = (x != 0) & (x != 1)
            h = self.C[ok & (famlib3.vpow(x, r, self.C) == 1)]
            self.kids[q] = [int(t) for t in h.tolist() if t != q]
            self.eff.setdefault(q, 0)
            n0 += 1
        self.save()
        return n0

    def ranked_starts(self, limit=300):
        """Primes = 1 (mod r) below 1e8 ordered by how many primes = 1 (mod r) their current graph reaches."""
        sizes = {}
        for q in self.C.tolist():
            seen, _ = self.reach([q])
            sizes[q] = sum(1 for v in seen if v % self.r == 1)
        return sorted(sizes, key=lambda q: (-sizes[q], q))[:limit], sizes

    def reach(self, roots):
        seen, st, fr = set(roots), list(roots), []
        while st:
            q = st.pop()
            if q in self.kids:
                for l in self.kids[q]:
                    if l not in seen:
                        seen.add(l)
                        st.append(l)
            else:
                fr.append(q)
        return seen, fr

    def not_p(self, x):
        """True if x cannot be p: x not = 1 (mod r), or x = 3 (mod 4), or Corollary D' (no deep witness)."""
        r = self.r
        if x % r != 1 or x % 4 == 3:
            return True
        if x not in self.notp:
            ok = x >= self.xmin
            if ok:
                for w in self.ws:  # x^(w-1) = 1 mod w^beta implies = 1 mod w^2: cheap filter first
                    if w != x and pow(x, w - 1, w * w) == 1 and pow(x, w - 1, w ** self.beta) == 1:
                        ok = False
                        break
            self.notp[x] = ok
        return self.notp[x]

    def grow(self, roots, budget, stop):
        """Expand the forced graph of `roots` (smallest unexpanded vertex first, then deeper ECM on the
        smallest vertex) until stop(seen) is true, the budget runs out, or nothing is left to try."""
        t0, n = time.time(), 0
        while True:
            seen, fr = self.reach(roots)
            s = stop(seen, n, not fr)
            if s:
                return s, seen
            if time.time() - t0 > budget:
                return "open", seen
            if fr:
                for v in sorted(fr)[:16]:  # sieve-only expansions are cheap: take several at once
                    self.expand(v, 0)
            else:
                c = [v for v in seen if self.eff.get(v, 0) < TIERS[-1]]
                if not c:  # last resort: 64-bit ECM where Phi_r(v) is small (at most 700 digits)
                    c = [v for v in seen if self.eff.get(v, 0) < 64 and (self.r - 1) * math.log10(v) <= 700]
                    if not c:
                        return "dead", seen
                    v = min(c)
                    self.expand(v, 64)
                else:
                    v = min(c)
                    self.expand(v, next(t for t in TIERS if t > self.eff.get(v, 0)))
            n += 1
            if n % 40 == 0:
                self.save()

    def certify(self, h, budget):
        """Grow the hub's reach until |T| >= 2beta + 1 with phantoms."""
        r, need = self.r, self.need
        best = [0]

        def stop(seen, n, nofront):
            kT = sum(1 for v in seen if v % r == 1)
            if kT >= need:
                best[0] = max(best[0], kT)
                return "hub"
            if kT >= need // 2 - 5 and (n % 24 == 0 or nofront):
                _, ph, tot = phantom.count(r, seen)
                best[0] = max(best[0], tot)
                if tot >= need:
                    return "hub"
            return None

        status, seen = self.grow([h], budget, stop)
        return status, best[0], len(seen)

    def closure(self, hub):
        rev = {}
        for q, ls in self.kids.items():
            for l in ls:
                rev.setdefault(l, []).append(q)
        A, st = {hub}, [hub]
        while st:
            v = st.pop()
            for q in rev.get(v, []):
                if q not in A and self.not_p(q):
                    A.add(q)
                    st.append(q)
        return A

    def bound(self, A, U=2 * 10**6, zmax=10**8):
        r = self.r
        cand = famlib2.primes_upto(U)
        cand = cand[(cand >= 3) & (cand != r) & (cand % r != 1)]
        inA = np.array(sorted(x for x in A if x < U), dtype=np.int64)
        mask = np.isin(cand, inA)
        Zc = sorted(z for z in A if z % r == 1 and z < zmax)
        for z in Zc:
            x = cand % np.int64(z)
            mask |= (x != 1) & (famlib3.vpow(x, r, np.int64(z)) == 1)
        keep = cand[~mask]
        assert len(keep) >= self.Y, "extend U"
        k = keep[:self.Y].astype(np.float64)
        return math.exp(float(np.sum(np.log(k / (k - 1.0))))), keep, len(Zc)


def root_try(G, budget):
    """Grow the graph from r itself (r is in S by Lemma G'); if it certifies, write a root-mode certificate."""
    r = G.r
    for q, e in list(G.eff.items()):  # vertices skipped earlier for size get their ECM now
        if e == 999 and (r - 1) * math.log10(q) <= G.max_digits:
            G.eff[q] = 0
    status, tot, nv = G.certify(r, budget)
    G.save()
    print(f"  root try {r}: {status}, |T| >= {tot}, reach {nv}", flush=True)
    if status == "hub":
        seen, _ = G.reach([r])
        cert = {"kind": "prime-r deep-kill certificate", "mode": "root", "r": r, "beta": G.beta, "roots": [r],
                "B0": G.B0, "yamada_bound": G.Y, "phantoms": True,
                "results": {"status": "closed", "count": tot, "vertices": nv},
                "adj": {str(q): G.kids[q] for q in seen if q in G.kids},
                "pratt": {str(k): v for k, v in G.pratt.items()}}
        json.dump(cert, open(f"certs/prime_{r}_root_deep.json", "w"))
        print("root certificate written", flush=True)
        return True
    return False


def run(r, X=4000, M=None, per_item=40, hub_budget=2400, total_limit=40000, hub=None, ntry=30, every=40,
        max_digits=2500, root_budget=0, smart=False):
    G = Graph(r, max_digits=max_digits)
    R = float(G.R)
    t0 = time.time()
    if root_budget and root_try(G, root_budget):
        return 0.0, R
    st_file = f"certs/r{r}_deadroot.json"
    try:
        state = json.load(open(st_file))
    except Exception:
        state = {"hub": None, "classes": {}, "hubtries": {}}
    tprimes = [int(t) for t in pari.primes([2, 10**7]) if int(t) % (2 * r) == 1]
    print(f"r={r} beta={G.beta} Y={G.Y} R={R:.5f} pmin={G.xmin} T-primes below 1e7: {len(tprimes)}", flush=True)
    starts = tprimes
    if smart:
        ts = time.time()
        n0 = G.sieve_all()
        starts, sizes = G.ranked_starts()
        print(f"  sieve graph: {n0} new sieve expansions; best starts {[(q, sizes[q]) for q in starts[:8]]} "
              f"({time.time() - ts:.0f}s)", flush=True)
    hub = hub or state["hub"]
    if hub is None:
        for t in starts[:ntry]:
            if str(t) in state["hubtries"]:
                continue
            ts = time.time()
            status, tot, nv = G.certify(t, hub_budget)
            state["hubtries"][str(t)] = [status, tot, nv]
            G.save()
            json.dump(state, open(st_file, "w"))
            print(f"  hub try {t}: {status}, |T| >= {tot}, reach {nv}, {time.time() - ts:.0f}s", flush=True)
            if status == "hub" and G.not_p(t):
                hub = t
                break
        assert hub is not None, "no hub found"
        state["hub"] = hub
        json.dump(state, open(st_file, "w"))
    A = G.closure(hub)
    b, keep, nz = G.bound(A)
    print(f"hub {hub}: Z has {len(A)} primes ({nz} class primes below 1e8); bound {b:.5f} vs R {R:.5f}", flush=True)
    # items: candidates u (impact ~ 1/u) and T-primes t (class density ~ r/t on a tail of log-weight ~ 1/2)
    M = M or 2 * X * r
    items = [(u, u) for u in (int(v) for v in pari.primes([3, X])) if u != r and u % r != 1]
    items += [(2 * t / r, t) for t in tprimes if t <= M]
    items.sort()
    n = 0
    for key, x in items:
        if b <= R or time.time() - t0 > total_limit:
            break
        if x in A or state["classes"].get(str(x)) in ("in", "dead"):
            continue
        budget = per_item * (4 if x < 100 else 2 if x < 1000 else 1)
        status, _ = G.grow([x], budget, lambda seen, n, nf: "in" if seen & A else None)
        if status == "in":
            A = G.closure(hub)
            if x not in A:
                status = "blocked"
        state["classes"][str(x)] = status
        n += 1
        if n % every == 0:
            b, keep, nz = G.bound(A)
            G.save()
            json.dump(state, open(st_file, "w"))
            cls = state["classes"]
            dead_small = [int(u) for u, s in cls.items() if s != "in" and int(u) % r != 1 and int(u) < 200]
            print(f"  key {key:.0f} (x={x}): Z {len(A)} ({nz} classes); bound {b:.5f} vs R {R:.5f}; "
                  f"not-in small u: {sorted(dead_small)[:12]}; {time.time() - t0:.0f}s", flush=True)
    b, keep, nz = G.bound(A)
    G.save()
    json.dump(state, open(st_file, "w"))
    print(f"r={r}: Z {len(A)}, bound {b:.5f} vs R {R:.5f} -> {'CLOSED' if b <= R else 'not yet'} "
          f"({time.time() - t0:.0f}s)", flush=True)
    if b <= R:
        cert = {"kind": "prime-r Z-closure certificate", "mode": "zset", "r": r, "beta": G.beta, "B0": G.B0,
                "hub": hub, "zmax": 10**8, "phantoms": True, "yamada_bound": G.Y,
                "results": {"bound": b, "R": R, "Z": len(A)},
                "adj": {str(q): ls for q, ls in G.kids.items()},
                "pratt": {str(k): v for k, v in G.pratt.items()}}
        json.dump(cert, open(f"certs/prime_{r}_zset.json", "w"))
        print("certificate written", flush=True)
    return b, R


if __name__ == "__main__":
    pari.allocatemem(150 * 10**6, 400 * 10**6, silent=True)
    run(int(sys.argv[1]))
