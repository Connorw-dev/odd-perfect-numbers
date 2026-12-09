# Fletcher–Nielsen–Ochem's open case P = {3, 5, 7}

**Status:** Computed. Certificates for 1,213 primes pass a standalone checker with 0 failures; no fresh referee yet.
Claim C49. 8 December 2026.

## The question

Fletcher, Nielsen and Ochem (Math. Comp. 81, 2012, §12) study odd perfect numbers in which every non-special
exponent e has 3 | e + 1 or 5 | e + 1, and prove the smallest prime factor lies between 10⁸ and 10¹⁰⁰⁰. They ask
about P = {3, 5, 7} (3, 5 or 7 divides every e + 1). Their method for the prime 5 fails there; they expected 3 to be
doable by abundancy.

## Result

If every non-special exponent e of an odd perfect number has 3, 5 or 7 dividing e + 1, then its smallest prime
factor is not any prime in [13, 10007] except these 12:

    1117, 1297, 1327, 1831, 3307, 4637, 7307, 7547, 8293, 8741, 9103, 9371

So it is 3, 5, 7, 11, one of those 12, or above 10007. Each exception stops at a cyclotomic value of 80 to 500
digits with no factor found; 11 exceeded the search budget.

**The prime 3 is not done.** The abundancy search reproduces their P = {3, 5} proof that 3 ∤ N in 85 case nodes
(they report about 1,000). For P = {3, 5, 7} it ran past 72,000 nodes at depth 122 without finishing, and their
"forced prime" variant could not force 13 within 20,000 nodes.

## Method

If q0 is the smallest prime factor, every prime factor of Φ₃(q), Φ₅(q) or Φ₇(q) (whichever the exponent of q allows)
and of (p + 1)/2 is at least q0. A node is impossible when every option has a prime factor below q0 or a prime factor
already shown impossible. Any prime factor found by partial factoring may continue the chain, since every prime factor
of Φ_d(q) divides N; full factorization is not needed. Certificates are acyclic.

## How to check

    python3 checkers/verify_smallest_prime_P.py certificates/fno-357/smallest_prime_357.json --range 13 10007

Under a second. Expected: `roots checked: 1213 | failures: 0` and the 12 primes above listed as uncovered
(`verify_357_output.txt`). `smallest357_results.jsonl` has one record per prime, including the failures.

## Files

    certificates/fno-357/smallest_prime_357.json       the certificates (sha256 d5fba09f…)
    search/fno-357/smallest357.py                      the search (resumable)
    search/fno-357/abund*.py, force.py                 the unfinished searches for q0 = 3
    checkers/verify_abundance_tree.py                  checker for abundancy case trees, for when 3 is done

## Next steps

Deeper ECM on the 12 walls; push past 10⁴; for q0 = 3, prove forced primes with a better heuristic before the case
split.
