#!/usr/bin/env python3
r"""
verify_fast.py -- same statement as verify_exponents.py, for large certificates.

Python part : loads a family_7-style certificate (edges q -> l, l prime, l != 7, l | Phi_7(q)), checks every edge
              and the primality of every vertex (deterministic Miller-Rabin, a proof below 3.3e24; PARI isprime above), computes for every
              prime l = 1 mod 7 below LIM the exact weights v_l(Phi_7(y)) of all vertices y.
C part      : for every placement x of the special prime (no vertex, or a vertex = 1 mod 4) a plain breadth-first
              search from 7 that never enters x; then K(x) = number of reached vertices other than 7,
              C_l(x) = sum of the weights of the reached vertices, and the minima over x (classes p = 1 mod 4 and
              p = 1 mod 12), together with the lower bounds for Omega(N) and log10 N, and the forced abundancy
              h(7) * prod h(v) over reached v * (x+1)/x with h(v) = sigma(v^6)/v^6 (double precision).
usage: python3 verify_fast.py CERT.json OUT.json [LIM]
"""
import json, sys, math, time, os, subprocess
from collections import defaultdict
import numpy as np

cert = sys.argv[1]; out = sys.argv[2]; LIM = int(sys.argv[3]) if len(sys.argv) > 3 else 20000
SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
_pari = None; n_pari = 0
def is_prime(n):
    global _pari, n_pari
    if n < 2: return False
    for p in SMALL:
        if n % p == 0: return n == p
    if n >= 3317044064679887385961981:      # beyond the proven range of the Miller-Rabin base set: PARI isprime (a proof)
        if _pari is None:
            import cypari2
            _pari = cypari2.Pari(); _pari.allocatemem(1000 * 10 ** 6, silent=True)
        n_pari += 1
        return bool(_pari.isprime(n))
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in SMALL:
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

t0 = time.time()
d = json.load(open(cert))
assert d['s'] == 7 and d['root'] == 7
adj = {int(q): [int(x) for x in ch] for q, ch in d['adjacency']}
V = set(adj)
for ch in adj.values(): V.update(ch)
for q, ch in adj.items():
    phi = (q ** 7 - 1) // (q - 1)
    for l in ch: assert l != 7 and phi % l == 0, (q, l)
for v in V: assert is_prime(v) and (v == 7 or v % 7 == 1), v
V = sorted(V); n = len(V); idx = {v: i for i, v in enumerate(V)}
assert V[0] == 7
print('certificate ok:', n, 'vertices,', sum(len(c) for c in adj.values()), 'edges, all vertices prime (', n_pari, 'of them above 3.3e24, proved by PARI isprime )', round(time.time() - t0, 1), 's', flush=True)

# weights v_l(Phi_7(y)) for primes l = 1 mod 7 below LIM
Ls = [l for l in range(8, LIM, 7) if is_prime(l)]
M30 = (1 << 30) - 1
NLIMB = (max(V).bit_length() + 29) // 30
limbs = [np.array([(v >> (30 * k)) & M30 for v in V], dtype=np.int64) for k in range(NLIMB)]
wlist = defaultdict(list); total = []
for li, l in enumerate(Ls):
    r = np.zeros(n, dtype=np.int64)
    for k in range(NLIMB): r = (r + (limbs[k] % l) * pow(2, 30 * k, l)) % l
    r2 = r * r % l; r4_ = r2 * r2 % l; r7 = r4_ * r2 % l * r % l
    tot = 0
    for i in np.nonzero((r7 == 1) & (r != 1))[0]:
        y = V[int(i)]
        if y == l: continue
        phi = (y ** 7 - 1) // (y - 1); m = 0
        while phi % l == 0: phi //= l; m += 1
        assert m >= 1
        wlist[int(i)].append((li, m)); tot += m
    total.append(tot)
print('weights for', len(Ls), 'primes below', LIM, round(time.time() - t0, 1), 's', flush=True)

# input file for the C program
inp = out + '.in'
with open(inp, 'w') as f:
    off = [0]; flat = []
    for v in V:
        ch = adj.get(v, [])
        flat.extend(idx[c] for c in ch); off.append(len(flat))
    f.write('%d %d %d\n' % (n, len(flat), len(Ls)))
    f.write(' '.join(map(str, off)) + '\n'); f.write(' '.join(map(str, flat)) + '\n')
    f.write(' '.join('1' if v % 4 == 1 else '0' for v in V) + '\n')
    f.write(' '.join('1' if v % 12 == 1 else '0' for v in V) + '\n')
    f.write(' '.join(repr(math.log10(v)) for v in V) + '\n')
    lmap = {l: i for i, l in enumerate(Ls)}
    f.write(' '.join(str(lmap.get(v, -1)) for v in V) + '\n')
    f.write(' '.join(map(str, total)) + '\n')
    woff = [0]; wl = []; wm = []
    for i in range(n):
        for (li, m) in wlist.get(i, ()): wl.append(li); wm.append(m)
        woff.append(len(wl))
    f.write(' '.join(map(str, woff)) + '\n'); f.write(' '.join(map(str, wl)) + '\n'); f.write(' '.join(map(str, wm)) + '\n')
    # abundancy: log h(v) with h(v) = sigma(v^6)/v^6, and log((v+1)/v) for the special prime
    f.write(' '.join(repr(math.log1p(sum(float(v) ** (-i) for i in range(1, 7)))) for v in V) + '\n')
    f.write(' '.join(repr(math.log1p(1.0 / v)) for v in V) + '\n')

CSRC = r'''
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
static ll r14(ll c){ if(c<6) c=6; return c+(((6-c)%14)+14)%14; }
static ll r4(ll c){ if(c<1) c=1; return c+(((1-c)%4)+4)%4; }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int n,m,nl,i,e,x;
  if(fscanf(f,"%d %d %d",&n,&m,&nl)!=3) return 1;
  int*off=malloc((n+1)*sizeof(int)),*adj=malloc((m+1)*sizeof(int));
  for(i=0;i<=n;i++) fscanf(f,"%d",&off[i]);
  for(i=0;i<m;i++) fscanf(f,"%d",&adj[i]);
  int*f4=malloc(n*sizeof(int)),*f12=malloc(n*sizeof(int)),*lidx=malloc(n*sizeof(int));
  double*lg=malloc(n*sizeof(double));
  for(i=0;i<n;i++) fscanf(f,"%d",&f4[i]);
  for(i=0;i<n;i++) fscanf(f,"%d",&f12[i]);
  for(i=0;i<n;i++) fscanf(f,"%lf",&lg[i]);
  for(i=0;i<n;i++) fscanf(f,"%d",&lidx[i]);
  ll*total=malloc((nl+1)*sizeof(ll)); for(i=0;i<nl;i++) fscanf(f,"%lld",&total[i]);
  int*woff=malloc((n+1)*sizeof(int)); for(i=0;i<=n;i++) fscanf(f,"%d",&woff[i]);
  int nw=woff[n]; int*wl=malloc((nw+1)*sizeof(int)),*wm=malloc((nw+1)*sizeof(int));
  for(i=0;i<nw;i++) fscanf(f,"%d",&wl[i]);
  for(i=0;i<nw;i++) fscanf(f,"%d",&wm[i]);
  double*lh=malloc(n*sizeof(double)),*lx=malloc(n*sizeof(double));
  for(i=0;i<n;i++) fscanf(f,"%lf",&lh[i]);
  for(i=0;i<n;i++) fscanf(f,"%lf",&lx[i]);
  fclose(f);
  int*queue=malloc(n*sizeof(int)); char*seen=malloc(n); ll*C=malloc((nl+1)*sizeof(ll));
  ll Kmin[2]={1LL<<60,1LL<<60}, Omin[2]={1LL<<60,1LL<<60}; int Karg[2]={-2,-2},Oarg[2]={-2,-2},Larg[2]={-2,-2};
  double Lmin[2]={1e300,1e300};
  double Amin[2]={1e300,1e300}, A0=0; int Aarg[2]={-2,-2};
  ll*Emin=malloc(2*(nl+1)*sizeof(ll)); int*Earg=malloc(2*(nl+1)*sizeof(int));
  for(i=0;i<2*nl;i++){Emin[i]=1LL<<60;Earg[i]=-2;}
  long np4=0,np12=0;
  for(x=-1;x<n;x++){
    if(x==0) continue; if(x>0 && !f4[x]) continue;
    memset(seen,0,n); seen[0]=1; int head=0,tail=0; queue[tail++]=0;
    while(head<tail){ int q=queue[head++]; for(e=off[q];e<off[q+1];e++){ int c=adj[e]; if(c!=x && !seen[c]){seen[c]=1;queue[tail++]=c;} } }
    ll K=tail-1;
    memcpy(C,total,nl*sizeof(ll));
    for(i=0;i<n;i++) if(!seen[i]) for(e=woff[i];e<woff[i+1];e++) C[wl[e]]-=wm[e];
    ll e7=r14(K), Om=e7; double L=e7*lg[0];
    for(i=1;i<n;i++) if(seen[i]){ ll ee = lidx[i]>=0 ? r14(C[lidx[i]]) : 6; Om+=ee; L+=ee*lg[i]; }
    if(x>0){ ll a = lidx[x]>=0 ? r4(C[lidx[x]]) : 1; Om+=a; L+=a*lg[x]; } else Om+=1;
    double A=0; for(i=0;i<n;i++) if(seen[i]) A+=lh[i];
    if(x>0) A+=lx[x]; else A0=A;
    int cls;
    for(cls=0;cls<2;cls++){
      if(cls==1 && x>0 && !f12[x]) continue;
      if(cls==0) np4++; else np12++;
      if(K<Kmin[cls]){Kmin[cls]=K;Karg[cls]=x;}
      if(Om<Omin[cls]){Omin[cls]=Om;Oarg[cls]=x;}
      if(L<Lmin[cls]){Lmin[cls]=L;Larg[cls]=x;}
      if(A<Amin[cls]){Amin[cls]=A;Aarg[cls]=x;}
      for(i=0;i<nl;i++) if(C[i]<Emin[cls*nl+i]){Emin[cls*nl+i]=C[i];Earg[cls*nl+i]=x;}
    }
  }
  int cls;
  for(cls=0;cls<2;cls++){
    printf("%ld %lld %d %lld %d %.6f %d %.12f %d %.12f\n", cls==0?np4:np12, Kmin[cls],Karg[cls],Omin[cls],Oarg[cls],Lmin[cls],Larg[cls],Amin[cls],Aarg[cls],A0);
    for(i=0;i<nl;i++) printf("%lld %d ",Emin[cls*nl+i],Earg[cls*nl+i]);
    printf("\n");
  }
  return 0;
}
'''
csrc = out + '.c'; exe = out + '.exe'
open(csrc, 'w').write(CSRC)
subprocess.run(['gcc', '-O2', '-o', exe, csrc], check=True)
r = subprocess.run([exe, inp], capture_output=True, text=True, check=True)
lines = r.stdout.strip().split('\n')
res = {}
def name(i): return None if i < 0 else V[i]
for ci, cls in enumerate(('4', '12')):
    a = lines[2 * ci].split(); b = lines[2 * ci + 1].split()
    E = {str(l): [int(b[2 * i]), name(int(b[2 * i + 1]))] for i, l in enumerate(Ls)}
    res[cls] = {'placements': int(a[0]), 'K': [int(a[1]), name(int(a[2]))], 'Omega_min': [int(a[3]), name(int(a[4]))],
                'log10N_min': [float(a[5]), name(int(a[6]))], 'E': E, 'total_no_p_in_V': {str(l): total[i] for i, l in enumerate(Ls)},
                'abundancy_min': [math.exp(float(a[7])), name(int(a[8]))], 'abundancy_p_outside': math.exp(float(a[9]))}
    print('   forced abundancy (7 and all forced primes with exponent 6, times (x+1)/x): p outside the graph', res[cls]['abundancy_p_outside'], ' minimum over placements', res[cls]['abundancy_min'])
    print('class p = 1 mod', cls, ': placements', a[0], ' K =', res[cls]['K'], ' Omega(N) >=', res[cls]['Omega_min'], ' log10 N >=', res[cls]['log10N_min'])
    for l in Ls[:16]: print('   ', l, total[Ls.index(l)], E[str(l)])
    for thr in (1, 6, 7, 20, 48, 49, 342, 343, 2400, 2401, 16806, 16807):
        ff = next((l for l in Ls if E[str(l)][0] < thr), None)
        print('    E_l >=', thr, 'for every prime l = 1 mod 7 below', ff, '; count below', LIM, ':', sum(1 for l in Ls if E[str(l)][0] >= thr))
json.dump(res, open(out, 'w'))
os.remove(inp)
print('written', out, round(time.time() - t0, 1), 's')
