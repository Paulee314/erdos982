# Partial results on Erdős Problem #982 (status at 3 December 2026)

This folder publishes everything found while trying to go beyond the small-n verification in the rest of this repository: proved lemmas, a Lean formalisation, exact small-n computations, refuted conjectures, methods that cannot work, and the open step. **It does not solve the problem and does not improve the published record.** Start with the report.

| Folder / file | Contents |
|---|---|
| `report/` | Status report (PDF and Markdown source). Read this first. The supplementary note (added in v2.1) gives the arguments behind four items the report only states: points on few circles, the touch rule, the rhombus case of the matching rule, and good pairs across caps. |
| `attempts_register.md` | Register of every attack tried, with verdict (refuted, ceiling, proved, conditional, null, alive), in the order of work. Dated log entries are kept as written. |
| `surplus_route.md` | Working note on the surplus ledger, the stability zone, the few-circles result and small-n data (22 to 24 Nov 2026). |
| `lean/` | Lean 4 project (Lean 4.33.1, Mathlib): 76 results, standard axioms only, no `sorry`. Build with `lake build Erdos982`. |
| `lp_dual/` | The explicit dual for the no-share linear program: `dual24.json`, the exact checker `verify_exact.py`, the finite-n checker, the note with the proof, and a reviewer's report. |
| `lp_dual_independent_check/` | A second, independently written check of the same dual (grid checks, MILP for the minimum of F, brute force for n = 12 to 19). |
| `crosscap/` | SAT search code for cross-cap pairs (`gmin_iso_caps.py` and libraries) and the run records. |
| `small_n/` | SAT code for the sum conjecture, total surplus, Danzer-type polygons, pairing, seen, touch and matching rules, with results. |
| `matching/` | Matching test at n = 10: exclusion scripts and the list of near-miss patterns with the method that excludes each. |
| `few_circles_check/` | Added in v2.1. A short exact computation (sympy) for the key step of the few-circles theorem: the concentric cubic has no additive structure, for all radii at once. |
| `shared_corner_exact/` | Exact (Gröbner basis) exclusion of the 207 "two 3-classes sharing a corner" patterns: 181 proved impossible, 26 open. |
| `run_records/` | One compressed file per run: the list of finished pieces with model counts and CPU time, and `MANIFEST.txt`. |

## Update, 3 December 2026 (v2.1)

- Added `report/Erdos982_supplementary_note_2026-12-03` (PDF and Markdown) and `few_circles_check/`.
- The matching test at n = 10 is finished; Section 6.2 of the report and the known gaps below now give the final counts.
- The stability-zone result (points near a circle) is now also a standalone Lean project, [Paulee314/erdos982-lean](https://github.com/Paulee314/erdos982-lean), registered as [PALOMAR-2026-12-03-000056](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000056&version=1).

## How to read the claims

Each claim in the report carries a level: LEAN, PROVED, EXACT (SAT plus exact certificates, solver only), CONDITIONAL, NUMERICAL or REFUTED. Most computer results here have no proof logs; the n ≤ 12 verification of #982 elsewhere in this repository does.

## Known gaps

- The run "at least 19 good cross-cap pairs at n = 15" is unfinished: 112,966 of 115,975 pieces, no candidate found.
- The matching test at n = 10 is finished: all 4,261 candidate patterns are excluded, 3,026 exactly and 1,235 numerically (evidence, not proof). The tally is in `matching/FINAL_COUNTS_2026-12-03.md`. Among the numerical ones are 26 shared-corner patterns that were classified and 235 patterns without a rhombus that were not.
- Notes on the earlier kite-count route (Lemma M1, hub exclusion) are summarised in the report and register; the Lean files contain the formal statements.
- Paths inside scripts and logs refer to the author's machine. Scripts that used absolute paths now read `$ERDOS_ROOT`.

## Requirements

Python 3.9+, `python-sat`, `numpy`, `scipy`, `mpmath`; Singular for the algebraic exclusions; Lean 4 with Mathlib for `lean/`.

## Credits and AI use

See the last section of the report.
