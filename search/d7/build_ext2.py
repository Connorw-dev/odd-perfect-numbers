
import json, time, heapq, os, sys
import numpy as np, gmpy2
from multiprocessing import Pool
t0=time.time()
TLIMIT=float(sys.argv[1]) if len(sys.argv)>1 else 1500
BIGCAP=10**24
B=10**8
def primes_upto(n):
    s=np.ones(n//2,dtype=bool); s[0]=False
    for i in range(3,int(n**0.5)+1,2):
        if s[i//2]: s[i*i//2::i]=False
    return 2*np.nonzero(s)[0]+1
P=primes_upto(B); P14=P[P%14==1].astype(np.int64); del P
pari=None
def vmod(y,r):
    if y<(1<<62): return np.int64(y)%r
    limbs=[]; t=y
    while t: limbs.append(t&((1<<30)-1)); t>>=30
    acc=np.zeros(len(r),dtype=np.int64); m=np.int64(1<<30)%r
    for L in reversed(limbs): acc=(acc*m+np.int64(L))%r
    return acc
def expand(y):
    global pari
    if pari is None:
        import cypari2
        pari=cypari2.Pari(); pari.allocatemem(300*10**6)
    r=P14; b=vmod(y,r)
    b2=(b*b)%r; b4=(b2*b2)%r; b7=(((b4*b2)%r)*b)%r
    hits=r[(b!=1)&(b7==1)]
    fs=[int(x) for x in hits if int(x)!=y]
    n=(y**7-1)//(y-1); cof=n//7 if y%7==1 else n
    for f in fs:
        while cof%f==0: cof//=f
    big=[]; full=(cof==1)
    if cof>1:
        if cof<10**24:
            if gmpy2.is_prime(cof) and bool(pari.isprime(cof)): big=[int(cof)]; full=True
            else:
                F=pari.factor(cof); big=[int(x) for x in F[0]]; full=all(bool(pari.isprime(q)) for q in big)
                if not full: big=[]
        elif cof<10**100 and gmpy2.is_prime(cof):
            if bool(pari.isprime(cof)): big=[int(cof)]; full=True
        elif cof<10**58:
            try:
                F=pari('alarm(5, factor(%d))'%cof)
                if F.type()=='t_MAT':
                    ps=[int(x) for x in F[0]]
                    if all(bool(pari.isprime(q)) for q in ps): big=ps; full=True
            except Exception:
                pass
    ch=fs+[q for q in big if q!=7]
    for q in ch: assert n%q==0
    return (y,ch,full)
def dump(adj,path):
    json.dump({'s':7,'root':7,'rule':'edge q->l means l prime, l != 7, l | Phi_7(q); extension of family_7.json (d7 route), all proved prime factors kept (PARI isprime)','adjacency':[[q,ch] for q,ch in adj.items()]},open(path,'w'))
if __name__=='__main__':
    d=json.load(open('d7/family_7_ext.json'))
    adj0={int(q):[int(x) for x in ch] for q,ch in d['adjacency']}
    V=set(adj0)
    for ch in adj0.values(): V.update(ch)
    base=json.load(open('repo_v3/certificates/families/family_7.json'))
    basekeys=set(int(q) for q,ch in base['adjacency'])
    adj={q:ch for q,ch in adj0.items() if q in basekeys}          # keep the lead's expansions as they are
    # vertices expanded by the capped run are expanded again (their factors above 1e24 were dropped); known children are kept
    keep={q:ch for q,ch in adj0.items() if q not in basekeys}
    heap=[v for v in V if v not in adj]; heapq.heapify(heap)
    nfull=0
    pool=Pool(3)
    last=time.time()
    while heap and time.time()-t0<TLIMIT:
        batch=[heapq.heappop(heap) for _ in range(min(240,len(heap)))]
        for (y,ch,full) in pool.imap_unordered(expand,batch,chunksize=8):
            if y in keep: ch=sorted(set(ch)|set(keep[y]))
            adj[y]=ch; nfull+=full
            for q in ch:
                if q not in V:
                    V.add(q); heapq.heappush(heap,q)
        if time.time()-last>60:
            last=time.time()
            print('expanded',len(adj),'vertices',len(V),'queue',len(heap),'full',nfull,round(time.time()-t0,1),flush=True)
            dump(adj,'d7/family_7_ext2.partial.json')
    pool.close(); pool.join()
    for q,ch in keep.items():
        if q not in adj: adj[q]=ch
    dump(adj,'d7/family_7_ext2.json')
    print('FINAL expanded',len(adj),'vertices',len(V),'queue',len(heap),'full',nfull,round(time.time()-t0,1),flush=True)
