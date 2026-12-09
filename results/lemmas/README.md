# Lemmas

General tools behind the equal-exponent and family results. Throughout, N = p^a ∏_{q∈S} q^(e_q) is an odd perfect
number in Euler form (p ≡ a ≡ 1 mod 4).

| Lemma | Statement in one line | Status | Proof |
|---|---|---|---|
| G′ (C16) | If every non-special exponent is r − 1 for a prime r, then r \| N. A special case of Kanold (1941) | Lean (`lean/OPNPrimeDiv.lean`) | [notes/prime_case.md](../../notes/prime_case.md) |
| Deep kill (C22, C34) | With equal exponents 2β, every "outside" prime w of N except at most one has p^(w−1) ≡ 1 (mod w^β); so an explicit prime almost never can be p. Holds for composite 2β + 1 too | Checked | [notes/deep_kill.md](../../notes/deep_kill.md), [notes/generalizations.md](../../notes/generalizations.md) §1 |
| Phantom primes (C24) | A divisor sum with an unfactored cofactor still hides an uncounted prime ≡ 1 (mod r) | Checked (one gap found and fixed) | [notes/phantom.md](../../notes/phantom.md) |
| Hub budget (C27) | A prime h ≡ 1 (mod r), h ≠ p, divides the divisor sums of at most 2β primes of N | Checked | [notes/hub_budget.md](../../notes/hub_budget.md) |
| Z-closure (C29) | Primes proved absent from N rule out, backwards, every prime whose divisor sum they divide, and whole residue classes | Checked | [notes/z_closure.md](../../notes/z_closure.md) |
| Theorem A (C41) | Forced exponent profile: v_ℓ(N) is at least the minimum over placements of p of Σ v_ℓ(Φ_d(y)) over forced vertices y | Checked | [notes/d7_attempt.md](../../notes/d7_attempt.md) |
| Balance sheet (C33) | For prime r = 2β + 1, exactly 2β − v_r(a + 1) primes of N are ≡ 1 (mod r). Corollary: with 2β + 1 = 223, N > 10^263,000 | Draft | [notes/generalizations.md](../../notes/generalizations.md) §5 |
| Two-factor theorem (C37) | At most one free odd prime u \| p + 1 has u^β ∤ p + 1 | Draft (same valuation step as Gallardo–Rahavandrainy) | ledger |
| W-cap (C38) | A private-factor condition caps how many small candidates can divide N | Draft | ledger |

Where the literature already had a step, the notes say so: Kanold (1941) for Lemma G′ and Hughes's Theorem 1;
Gallardo and Rahavandrainy (2011) for the valuation step behind Lemma P′ and the first identity of the balance sheet.
