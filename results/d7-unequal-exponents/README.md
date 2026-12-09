# If 7 divides every exponent + 1

**Status:** Checked. Certificates pass standalone checkers and each round of the argument was refereed by a fresh
AI agent ("accept with fixes"; the fixes are applied in the notes). Claims C31, C40–C45. 7–8 December 2026.

## Hypothesis

H7: N = p^a ∏ q^(e_q) is an odd perfect number (Euler form) and 7 | e_q + 1 for every non-special q.
Nobody has ruled H7 out; it is the smallest open prime case after McDaniel (3) and Fletcher–Nielsen–Ochem (5).
These results do not rule it out either. They show how much such an N would need.

## Results under H7

- **3 ∤ N** (stated without printed proof by Evans and Pearlman 2007, their (1.5)); 5 and 11 do not both divide N;
  5 and 13 do not both divide N; p ≡ 1 (mod 12) and 3 ∤ a + 1. (C40, C43)
- **7^51918 divides N**, and so do 29^11485, 43^7611, 71^4476, 113^2884, 127^2543, 197^1596, 211^1554, 239^1281,
  281^1161, 337^877, 421^734 and 547^592. All 814 primes ≡ 1 (mod 7) below 47,419 divide N. (C41, C42)
- **ω(N) ≥ 51,913 distinct primes, Ω(N) ≥ 432,605, and N > 10^3,622,723.** (C42)
- **Pure case** (every e_q + 1 a power of 7): p ≡ 1 (mod 84), and no odd perfect number has every e_q + 1 in
  {7, 49, …, 7⁵}. (C44)
- A structure theorem for the general case, splitting σ(N) into a pure part and the rest. (C45)
- Kanold-type bounds with a single prime s dividing every e_q + 1: 7^16008 and 11^2012 divide N (C31). Unrefereed
  certificates by a consultant agent extend this to s ≤ 83, for example 13^2927 and 83^395 (C36, Draft). These
  replace the exponent 5 of Yamada's bound by thousands, for these primes.

## How it was proved

Theorem A (C41): for a certificate graph of forced primes from 7, the exponent of every prime ℓ in N is at least the
minimum, over all placements of the special prime, of how often ℓ divides Φ₇(y) for the forced vertices y. The
certificate C1 has 53,202 primes below 10²⁴ and 127,103 edges, all reachable from 7. Counting and abundancy
arguments on top of it give everything above. Full write-up, including the three referee rounds and the attacker
report: [notes/d7_attempt.md](../../notes/d7_attempt.md), [notes/d7_attacker_report.md](../../notes/d7_attacker_report.md),
[notes/generalizations.md](../../notes/generalizations.md) §3.

## How to check

C42 and C43 (the large certificate C1; needs a C compiler, since the per-placement searches are compiled C):

    python3 checkers/d7/verify_fast.py certificates/d7-unequal-exponents/family_7_ext.json /tmp/d7_out.json 50000

C40, C41 (the base certificate C0, pure Python) and C44 (pure case):

    python3 checkers/d7/verify_exponents.py certificates/equal-exponents/families/family_7.json /tmp/exp_out.json
    python3 checkers/d7/verify_pure.py certificates/equal-exponents/families/family_7.json \
        certificates/d7-unequal-exponents/pure_7.json

The base certificate (K₇ = 15,998) is also checked by `checkers/verify_opn_certificates.py`. The transcripts of the
runs behind the numbers above are in `certificates/d7-unequal-exponents/`.

## What would finish it

Ruling out H7 needs an upper bound on the exponent of 7, or a source of abundancy the forced graph cannot supply.
The ledger's dead ends D5–D8 record four ideas that fail and why.
