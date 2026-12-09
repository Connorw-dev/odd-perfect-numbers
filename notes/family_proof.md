# Equal-exponent odd perfect numbers with composite 2beta+1: lemmas and the family certificate

Setting throughout: N is an odd perfect number in Euler form
N = p^a * prod_{q in S} q^(g-1), p prime, p = a = 1 (mod 4), p not in S, S a non-empty set of odd primes,
and g = 2*beta + 1 (odd) is the common value of (exponent + 1) for every non-special prime.
T_s := {q in S : q = 1 (mod s)} for a prime s.

Standard facts: (F1) l prime, l does not divide n, l | Phi_n(q) => ord_l(q) = n, so l = 1 (mod n).
(F2) l prime, l | n: l | Phi_n(q) iff n = l^k * ord_l(q) with k >= 1, and then l || Phi_n(q) (l odd).
(F3) LTE: odd prime l, l | q - 1 => v_l(q^m - 1) = v_l(q - 1) + v_l(m).
(F4) n >= 2, x >= 2 => Phi_n(x) > (x-1)^phi(n) >= 1.
(F6) sigma(q^(g-1)) = (q^g - 1)/(q - 1) = prod_{d | g, d > 1} Phi_d(q); it is odd and divides N for q in S.

## Lemma G (every prime factor of a composite g divides N)
If g is composite and s is a prime dividing g, then s | N.

Proof. Suppose s does not divide N. Pick n | g with s | n and n > s: n = s^2 if s^2 | g, otherwise n = s*s' for a
prime s' != s dividing g. Fix q in S (q != s).
(a) No q' in S has q' = 1 (mod s): else s | Phi_s(q') | sigma(q'^(g-1)) | N (Phi_s(1) = s).
(b) Every prime l | Phi_s(q) divides N, so l != s, so l = 1 (mod s) by F1, so l is not in S by (a): l = p.
    As Phi_s(q) > 1, p | Phi_s(q) and ord_p(q) = s.
(c) Phi_n(q) has a prime factor l not dividing n: otherwise its prime factors lie in {s, s'} minus {s} (s does not
    divide N), so Phi_n(q) is 1 or s' (F2: s' appears at most once); but Phi_n(q) > 2^phi(n) > s'. Then
    ord_l(q) = n, l = 1 (mod n), so l = 1 (mod s), so l = p by (a), so ord_p(q) = n != s, contradicting (b).
(For n = s^2 the only prime dividing n is s, which cannot divide N, so any prime factor works.)

Corollary: if s | g, g composite, s = 3 (mod 4), then s is in S and v_s(N) = g - 1.

## Lemma C (counting)
If s | g and s is in S, then |T_s| * v_s(g) <= g - 1, i.e. |T_s| <= floor((g-1)/v_s(g)).
Proof: for q in T_s, v_s(sigma(q^(g-1))) = v_s(g) (F3); all other factors of sigma(N) have v_s >= 0;
v_s(sigma(N)) = v_s(2N) = v_s(N) = g - 1.

## Lemma P (parity; used for g = s^k, k even, s = 1 mod 4)
If g = s^k with k even then p != s.
Proof: if p = s then v_s(N) = a. sigma(s^a) = 1 (mod s). For q in S with q != 1 (mod s), s | sigma(q^(g-1)) would
force ord_s(q) | s^k and ord_s(q) | s - 1, so ord_s(q) = 1: impossible; so those q contribute 0. Each q in T_s
contributes v_s(g) = k (F3). So a = k*|T_s| is even, contradicting a = 1 (mod 4).

## Theorem F (one certificate per prime s covers a whole family of g)
Let s be an odd prime and G a finite directed graph whose vertices are primes, with root s, and with an edge
q -> l only when l != s and l | Phi_s(q). For x in V(G), x != s, x = 1 (mod 4), let R(x) be the set of vertices
reachable from s in G - x; let R(none) be the set of vertices reachable from s in G (in the certificates every vertex
is reachable). Put K_s = min(|R(none)|, min_x |R(x)|) - 1.
Then for every composite g with s | g, s != p, and floor((g-1)/v_s(g)) < K_s, there is no odd perfect number of the
above form.

Proof. Suppose N exists. By Lemma G and s != p, s is in S. Let x = p if p is a vertex of G, else x = none.
Induction along any path from s avoiding x: if q is in S and q -> l is an edge, then l | Phi_s(q) | sigma(q^(g-1)) | N
(s | g), and l != p (l != x, or p is not a vertex), so l is in S. So every vertex of R(x) is in S. Every vertex other
than s is = 1 (mod s) (F1, since l != s). Hence |T_s| >= |R(x)| - 1 >= K_s > floor((g-1)/v_s(g)), contradicting Lemma C.
(p = 1 mod 4, so p cannot be a vertex = 3 mod 4; those x need no branch.)

Usage: s = 3 (mod 4) gives s != p for free. For s = 1 (mod 4) use Lemma P (g = s^k, k even), or, if g has two
distinct prime factors s, s' that both satisfy the bound with their own certificates, split on p = s (then s' != p)
versus p != s.
