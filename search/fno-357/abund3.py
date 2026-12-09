
import abund, abund2, math, time, json
from abund import logH, Phi, factor_partial, LOG2

class Search3(abund2.Search2):
    """Fail-first search that returns a certificate tree and logs progress."""
    def __init__(self, *a, log=None, **k):
        super().__init__(*a, **k); self.log = log; self.t0 = time.time(); self.last = 0
    def run(self):
        cnt = {self.q0: 1}
        try:
            ok, node = self.rec(cnt, {}, None, 0)
            return ok, node
        except RuntimeError:
            return None, None
    def note(self, depth):
        if self.log and self.nodes - self.last >= 2000:
            self.last = self.nodes
            with open(self.log, 'a') as f:
                f.write('%d nodes %d leaves %d depth %d maxdepth %.0fs\n' % (self.nodes, self.leaves, depth, self.maxd, time.time()-self.t0))
    def rec(self, cnt, br, special, depth):
        self.nodes += 1; self.note(depth)
        if self.nodes > self.budget: raise RuntimeError('budget')
        self.maxd = max(self.maxd, depth)
        if logH(cnt, br, special, self.P) > LOG2 + 1e-12:
            self.leaves += 1
            return True, {'leaf': 1}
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
                if self.forbid is not None:
                    sm = [r for r in fac if r < self.forbid]
                    if sm:
                        info.append((o, 'small', min(sm), None)); continue
                cnt2 = dict(cnt)
                for r, k in fac.items(): cnt2[r] = cnt2.get(r, 0) + k
                br2 = dict(br); br2[q] = o
                sp2 = q if o == 's' else special
                L = logH(cnt2, br2, sp2, self.P)
                if L > LOG2 + 1e-12:
                    info.append((o, 'leaf', fac, None)); continue
                nopen += 1; worst = min(worst, L)
                info.append((o, 'open', fac, (L, cnt2, br2, sp2)))
            key = (nopen, -worst, q)
            if best is None or key < best[0]:
                best = (key, q, info)
            if nopen == 0:
                break
        key, q, info = best
        node = {'q': q, 'opts': []}
        # hardest open child first
        order = sorted(info, key=lambda t: (t[1] != 'open', t[3][0] if t[3] else 0))
        for o, kind, x, st in order:
            if kind == 'small':
                node['opts'].append({'o': o, 'small': x}); continue
            facl = [[r, k] for r, k in sorted(x.items())]
            if kind == 'leaf':
                self.leaves += 1
                node['opts'].append({'o': o, 'fac': facl, 'child': {'leaf': 1}}); continue
            ok, sub = self.rec(st[1], st[2], st[3], depth + 1)
            if not ok:
                return False, None
            node['opts'].append({'o': o, 'fac': facl, 'child': sub})
        return True, node
