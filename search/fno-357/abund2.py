
import abund, math
from abund import logH, Phi, factor_partial, LOG2

class Search2(abund.Search):
    """Branch on the known prime whose options leave the fewest children open
    (ties: larger worst-case child abundance, then smaller prime)."""
    def __init__(self, *a, cand=40, **k):
        super().__init__(*a, **k); self.cand = cand
    def child(self, cnt, br, special, q, o):
        F = (q + 1) // 2 if o == 's' else Phi(q, o)
        fac = factor_partial(F, self.bits)
        if self.forbid is not None and any(r < self.forbid for r in fac):
            return None  # impossible option (a prime below the smallest prime)
        cnt2 = dict(cnt)
        for r, k in fac.items():
            cnt2[r] = cnt2.get(r, 0) + k
        br2 = dict(br); br2[q] = o
        sp2 = q if o == 's' else special
        return cnt2, br2, sp2
    def rec(self, cnt, br, special, depth):
        self.nodes += 1
        if self.nodes > self.budget: raise RuntimeError('budget')
        self.maxd = max(self.maxd, depth)
        if logH(cnt, br, special, self.P) > LOG2 + 1e-12:
            self.leaves += 1
            return True
        if depth >= self.maxdepth:
            return False
        un = sorted(q for q in cnt if q not in br)[:self.cand]
        if not un:
            return False
        best = None
        for q in un:
            kids = []
            nopen = 0; worst = 1e9
            for o in self.options(q, special):
                ch = self.child(cnt, br, special, q, o)
                if ch is None:
                    continue
                L = logH(ch[0], ch[1], ch[2], self.P)
                if L > LOG2 + 1e-12:
                    continue
                nopen += 1; worst = min(worst, L)
                kids.append((L, ch))
            key = (nopen, -worst, q)
            if best is None or key < best[0]:
                best = (key, kids)
            if nopen == 0:
                break
        if best[0][0] == 0:
            self.leaves += 1
            return True
        # explore open children, hardest (lowest abundance) first
        for L, ch in sorted(best[1], key=lambda t: t[0]):
            if not self.rec(ch[0], ch[1], ch[2], depth + 1):
                return False
        return True
