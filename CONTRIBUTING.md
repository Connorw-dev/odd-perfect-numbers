# Adding a result

The point of this repository is that anyone can re-check every claim without trusting whoever made it. New
material keeps that property.

## The standard

A result goes in the main table of the README only if:

1. **The statement is exact.** Every quantifier written out, every hypothesis named. If it depends on a published
   theorem, cite it with a DOI or arXiv number.
2. **Computation has a certificate.** The data the argument rests on (primes, edges "ℓ divides Φ_d(q)", counts,
   bounds) is saved as a file, and a checker that shares no code with the search recomputes it.
3. **The checker re-derives, never trusts.** It re-proves primality (deterministic Miller–Rabin below 3.3·10²⁴,
   a primality proof above), re-checks every divisibility by modular arithmetic, and redoes counts and abundancy
   bounds in exact or interval arithmetic.
4. **The argument has been read by someone who did not write it.** A fresh AI referee at minimum; a human
   mathematician before anything is called a theorem in public.
5. **Prior work is checked.** Search the literature for the statement before calling it new (Ochem's page,
   Nielsen's papers, arXiv, MathSciNet if available). Say what was searched.

Results that meet 1–2 but not 3–4 go in [RESULTS.md](RESULTS.md) with status **Computed** or **Draft**, never in
the README table.

## Where things go

For a result called `my-result`:

    results/my-result/README.md       claim, status, how it was proved, how to check, caveats
    certificates/my-result/           the data
    checkers/verify_<thing>.py        a new checker, or reuse an existing one
    notes/my-result.md                the full write-up, if longer than the README
    search/                           the code that found it (optional; not needed to check)

Then:

- add a row to [RESULTS.md](RESULTS.md) (and to the README table if it meets the standard);
- add a dated entry to [CHANGELOG.md](CHANGELOG.md);
- record the claim in the ledger: `python3 research-log/lab/lab.py --dir research-log claim add …` (see `python3 research-log/lab/lab.py -h`).

## Template for `results/<name>/README.md`

    # <one-line statement>

    **Status:** Lean | Checked | Computed | Draft. <who/what checked it, date>

    ## Statement
    <exact statement, with hypotheses>

    ## Why it matters
    <what was known before, with citations; what this adds>

    ## How it was proved
    <the idea in a paragraph or two; link to notes/ for the full proof>

    ## How to check
        python3 checkers/<checker>.py certificates/<name>/<file> <options>
    <expected output, run time, packages needed>

    ## Files
    <list, with sha256 for certificates>

    ## Caveats and open ends
    <what is not covered; what would strengthen it>

## Style

Plain statements, numbers with their source, no adjectives doing the work of evidence. If something failed,
say so and keep it: the dead ends in the ledger have saved as much time as the results.
