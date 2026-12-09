
import numpy as np, time, json, heapq, math
import cypari2, flint
from famlib2 import analyse, primes_upto
import famlib3
pari = famlib3.pari

def build_prime_ecm(g, P, forbid, B=10**8, max_expand=100000, time_limit=7200, ecm_bits=48,
                    ecm_max_digits=2500, check_every=25, save=None, log=print):
    """Forced-prime graph for PRIME g: root g (in S by Lemma G'), edges q -> l for primes l | Phi_g(q), l != g.
    Sieve with primes < B that are 1 mod g, plus partial ECM (flint factor_smooth) on Phi_g(q).
    forbid: placements of p excluded by a lemma (here [g], Lemma P')."""
    roots = [g]; needs = {g: g}
    Q = P[P < B]; C = Q[(Q % g == 1)]
    t0 = time.time(); adj = {}; seen = {g}; heap = [g]; res = None; necm = 0
    while heap and len(adj) < max_expand and time.time() - t0 < time_limit:
        q = heapq.heappop(heap)
        if q in adj: continue
        x = famlib3.q_mod(q, C); ok = (x != 0) & (x != 1)
        hits = set(C[ok & (famlib3.vpow(x, g, C) == 1)].tolist())
        digits = (g - 1) * math.log10(q)
        if digits <= ecm_max_digits:
            v = int(pari.polcyclo(g, q)); necm += 1
            for pr, e in flint.fmpz(v).factor_smooth(bits=ecm_bits):
                pr = int(pr)
                if pr > 1 and pr != g and pari.isprime(pr): hits.add(pr)
        hits.discard(q)
        adj[q] = sorted(hits)
        for l in hits:
            if l not in seen: seen.add(l); heapq.heappush(heap, l)
        if len(adj) % check_every == 0:
            res = analyse(roots, adj, roots, needs, forbid)
            log(f"  g={g}: expanded {len(adj)}, vertices {res[3]}, worst margin {res[1]}, failing {res[2][:6]}, {time.time()-t0:.0f}s, ecm {necm}", flush=True)
            if save: json.dump({str(k): v for k, v in adj.items()}, open(save, "w"))
            if res[0]: break
    res = analyse(roots, adj, roots, needs, forbid)
    if save: json.dump({str(k): v for k, v in adj.items()}, open(save, "w"))
    return {"g": g, "ok": res[0], "worst_margin": res[1], "failing_x": res[2], "vertices": res[3],
            "expanded": len(adj), "seconds": round(time.time() - t0, 1)}, adj
