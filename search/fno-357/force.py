
import abund, math, time, json
from abund import logH, Phi, factor_partial, LOG2

class Force:
    """AND-OR search from a root state.  A branch closes when the lower bound on
    abundance exceeds 2, or when the target prime X is known to divide N.
    Proves: root facts => X | N (or contradiction)."""
    def __init__(self, P, root, target=None, q0=3, budget=10**5, maxdepth=300, cand=15, bits=40, log=None):
        self.P = tuple(P); self.root = dict(root); self.X = target; self.q0 = q0
        self.budget = budget; self.maxdepth = maxdepth; self.cand = cand; self.bits = bits
        self.nodes = 0; self.leaves = 0; self.maxd = 0; self.log = log; self.t0 = time.time()
    def options(self, q, special):
        o = list(self.P)
        if q % 4 == 1 and special is None and q != self.q0:
            o.append('s')
        return o
    def closed(self, cnt, br, special):
        if self.X is not None and self.X in cnt:
            return 'hit'
        if logH(cnt, br, special, self.P) > LOG2 + 1e-12:
            return 'abundant'
        return None
    def run(self):
        try:
            return self.rec(dict(self.root), {}, None, 0)
        except RuntimeError:
            return None, None
    def rec(self, cnt, br, special, depth):
        self.nodes += 1
        if self.nodes > self.budget: raise RuntimeError('budget')
        self.maxd = max(self.maxd, depth)
        c = self.closed(cnt, br, special)
        if c:
            self.leaves += 1
            return True, {'leaf': c}
        if depth >= self.maxdepth:
            return False, None
        un = sorted(q for q in cnt if q not in br)[:self.cand]
        if not un:
            return False, None
        best = None
        for q in un:
            info = []; nopen = 0; worst = 1e9
            for o in self.options(q, special):
                F = (q + 1) // 2 if o == 's' else Phi(q, o)
                fac = factor_partial(F, self.bits)
                cnt2 = dict(cnt)
                for r, k in fac.items(): cnt2[r] = cnt2.get(r, 0) + k
                br2 = dict(br); br2[q] = o
                sp2 = q if o == 's' else special
                cc = self.closed(cnt2, br2, sp2)
                if cc:
                    info.append((o, cc, fac, None)); continue
                L = logH(cnt2, br2, sp2, self.P)
                nopen += 1; worst = min(worst, L)
                info.append((o, 'open', fac, (L, cnt2, br2, sp2)))
            key = (nopen, -worst, q)
            if best is None or key < best[0]:
                best = (key, q, info)
            if nopen == 0:
                break
        key, q, info = best
        node = {'q': q, 'opts': []}
        for o, kind, fac, st in sorted(info, key=lambda t: (t[1] != 'open', t[3][0] if t[3] else 0)):
            facl = [[r, k] for r, k in sorted(fac.items())]
            if kind != 'open':
                self.leaves += 1
                node['opts'].append({'o': o, 'fac': facl, 'child': {'leaf': kind}}); continue
            ok, sub = self.rec(st[1], st[2], st[3], depth + 1)
            if not ok:
                return False, None
            node['opts'].append({'o': o, 'fac': facl, 'child': sub})
        return True, node
