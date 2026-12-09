# Claim T1: no odd perfect number has every non-special exponent equal to 76

## Statement

There is no odd perfect number N of the form

    N = p^a * prod_{q in S} q^76,

where p is a prime with p = a = 1 (mod 4), S is a finite set of odd primes, p is not in S.
(Euler form with beta_i = 38 for every i, i.e. 2*beta_i + 1 = 77 = 7 * 11.
This is the Hagis-McDaniel equal-exponent case beta = 38.)

## Standard facts used

- (F1) If l is prime, l does not divide n, and l | Phi_n(q), then ord_l(q) = n, so l = 1 (mod n). (Nagell, Introduction to Number Theory, Thm 94; any text on cyclotomic polynomials.)
- (F2) If l is prime and l | n, then l | Phi_n(q) iff n = l^k * ord_l(q) for some k >= 1. Note that l | Phi_n(q) with n >= 2 forces l not dividing q (Phi_n(0) = 1), so ord_l(q) is defined whenever it is used.
- (F3) Lifting the exponent: for an odd prime l with l | q - 1, v_l(q^m - 1) = v_l(q - 1) + v_l(m) (standard "LTE lemma").
- (F4) For n >= 2 and integer x >= 2, Phi_n(x) > (x-1)^phi(n) >= 1, because |x - zeta| > x - 1 for every primitive n-th root of unity zeta != 1.
- (F5) Euler: an odd perfect number is p^a m^2 with p prime, p = a = 1 (mod 4), p not dividing m.
- (F6) (q^77 - 1)/(q - 1) = Phi_7(q) Phi_11(q) Phi_77(q).

## Proof

Suppose N is such an odd perfect number. By multiplicativity

    (*)  sigma(N) = sigma(p^a) * prod_{q in S} sigma(q^76) = 2N.

**Step 0 (forcing).** For q in S, sigma(q^76) = 1 + q + ... + q^76 is a sum of 77 odd numbers, so it is odd; it divides 2N, hence divides N. So every prime divisor of sigma(q^76) lies in S or equals p. A prime l = 3 (mod 4) dividing N lies in S, because p = 1 (mod 4).
S is non-empty: otherwise N = p^a and sigma(p^a)/p^a < p/(p-1) < 2.

**Step 1 (7 and 11 lie in S).** Suppose 7 does not divide N. Fix q in S (so q >= 3, q != 7).
- (a) No q' in S has q' = 1 (mod 7): otherwise Phi_7(q') = 1 + q' + ... + q'^6 = 7 = 0 (mod 7), and Phi_7(q') | sigma(q'^76) | N.
- (b) Let l be a prime divisor of Phi_7(q) (one exists by F4). Then l | N, so l != 7, so l = 1 (mod 7) by F1. By (a) l is not in S, so l = p. Hence p | Phi_7(q) and ord_p(q) = 7 by F1.
- (c) Let l be a prime divisor of Phi_77(q) (exists by F4). Then l | N, so l != 7. If l = 11, F2 would need ord_11(q) = 7, impossible since ord_11(q) | 10. So l does not divide 77, and F1 gives l = 1 (mod 77), so l = 1 (mod 7), so l = p by (a). Hence ord_p(q) = 77.
(b) and (c) contradict each other. So 7 | N; since 7 = 3 (mod 4), 7 is in S and v_7(N) = 76.
The same argument with 7 and 11 exchanged (Phi_11 in place of Phi_7; in (c), 7 | Phi_77(q) would need ord_7(q) = 11, impossible since ord_7(q) | 6) shows 11 is in S.

**Step 2 (counting).** Let T_7 = {q in S : q = 1 (mod 7)}. For q in T_7, F3 gives v_7(sigma(q^76)) = v_7(q^77 - 1) - v_7(q - 1) = v_7(77) = 1. Every other factor in (*) has non-negative 7-adic valuation. Hence

    |T_7| <= v_7(sigma(N)) = v_7(2N) = v_7(N) = 76.

**Step 3 (forced primes; certificate).** The file `certificate_beta38.json` lists 92 pairs (l, q) in an order in which every q is 7, 11, or an l listed earlier. For each pair: l is prime, l = 3 (mod 4), and l | sigma(q^76) = (q^77 - 1)/(q - 1). By induction along the list, every listed l is in S: its q is in S (Step 1, or induction), so l | N (Step 0), and l = 3 (mod 4) puts l in S. The certificate's witness list holds 77 distinct listed primes, each = 1 (mod 7). Hence |T_7| >= 77, contradicting Step 2. QED.

## Computation behind Step 3

For a prime l outside {7, 11}: l | sigma(q^76) iff q mod l is not 0 or 1 and q^77 = 1 (mod l). The search tested this for every prime l < 10^8 with l = 1 (mod 7) or l = 1 (mod 11) (no other prime except 7 and 11 can divide sigma(q^76)), starting from 7 and 11 and expanding only primes = 3 (mod 4), in first-in-first-out order. 73 expansions gave 77 forced primes = 1 (mod 7), all = 3 (mod 4); the certificate keeps those 77 and their ancestors only (92 primes, 53 distinct parents). Certificate file: certificate_beta38.json in the zip (the 92 pairs and 77 witnesses; `verify_opn_certificates.py` re-checks them).

Independent check (fresh referee, Claude Fable 5.2, own code in the cloud container): all 92 edges re-verified in exact integer arithmetic; its own search reached 77 forced primes = 1 (mod 7) after 71 expansions. No integer factorisation was needed; every step is a modular exponentiation. Largest prime in the certificate: 67,549,571.


---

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

## Lemma E (used for g = 361, 527, 779 and 961)
Every odd prime r dividing p + 1 lies in S.
Proof: a = 1 (mod 4), so a + 1 is even and p^2 - 1 divides p^(a+1) - 1; hence p + 1 = (p^2-1)/(p-1) divides
sigma(p^a) = (p^(a+1)-1)/(p-1). Since sigma(p^a) | sigma(N) = 2N, r divides N; r != p because r | p + 1. So r is in S.

## Theorem F' (several roots; used for the per-exponent certificates)
Let g be composite with prime factors s_1, ..., s_m (all in S or equal to p, by Lemma G). Take a finite graph of
primes with a super-root joined to every s_i, and edges q -> l only when l is a prime not dividing g with
l | (q^g - 1)/(q - 1). For each possible special prime x (a vertex = 1 mod 4 not excluded by Lemma P, or "p is not a
vertex"), let R(x) be the vertices reachable from the super-root avoiding x. If for every such x some s_i != x has
#{v in R(x) : v = 1 (mod s_i)} > floor((g-1)/v_{s_i}(g)), no odd perfect number has all non-special exponents g - 1.
Proof: as Theorem F. In branch x, every vertex of R(x) is in S (the roots other than x are in S by Lemma G and
s_i != p; each edge keeps us in S because its head divides N and differs from p); s_i != x = p is in S, and
Lemma C bounds the count. A branch may instead be closed with p = x fixed: then every forced prime other than x is
in S, and the odd primes dividing x + 1 may be added as roots (Lemma E).
