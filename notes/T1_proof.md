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

**Step 3 (forced primes; certificate).** The file `experiments/certificate_beta38.json` lists 92 pairs (l, q) in an order in which every q is 7, 11, or an l listed earlier. For each pair: l is prime, l = 3 (mod 4), and l | sigma(q^76) = (q^77 - 1)/(q - 1). By induction along the list, every listed l is in S: its q is in S (Step 1, or induction), so l | N (Step 0), and l = 3 (mod 4) puts l in S. The certificate's witness list holds 77 distinct listed primes, each = 1 (mod 7). Hence |T_7| >= 77, contradicting Step 2. QED.

## Computation behind Step 3

For a prime l outside {7, 11}: l | sigma(q^76) iff q mod l is not 0 or 1 and q^77 = 1 (mod l). The search tested this for every prime l < 10^8 with l = 1 (mod 7) or l = 1 (mod 11) (no other prime except 7 and 11 can divide sigma(q^76)), starting from 7 and 11 and expanding only primes = 3 (mod 4), in first-in-first-out order. 73 expansions gave 77 forced primes = 1 (mod 7), all = 3 (mod 4); the certificate keeps those 77 and their ancestors only (92 primes, 53 distinct parents). Certificate file: compact JSON, sha256 of its single line 87c6385a269921df857d37dac68d2e887ba3cc3e70e834a5faf71226b1d44907.

Independent check (fresh referee, Claude Fable 5.2, own code in the cloud container): all 92 edges re-verified in exact integer arithmetic; its own search reached 77 forced primes = 1 (mod 7) after 71 expansions. No integer factorisation was needed; every step is a modular exponentiation. Largest prime in the certificate: 67,549,571.
