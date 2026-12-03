# Partial results on Erdős Problem #982 (status at 3 December 2026)

This folder publishes everything found while trying to go beyond the small-n verification in the rest of this repository: proved lemmas, a Lean formalisation, exact small-n computations, refuted conjectures, methods that cannot work, and the open step. **It does not solve the problem and does not improve the published record.** Start with the report.

| Folder / file | Contents |
|---|---|
| `report/` | Status report (PDF and Markdown source). Read this first. |
| `attempts_register.md` | Register of every attack tried, with verdict (refuted, ceiling, proved, conditional, null, alive), in the order of work. Dated log entries are kept as written. |
| `surplus_route.md` | Working note on the surplus ledger, the stability zone, the few-circles result and small-n data (22 to 24 Nov 2026). |
| `lean/` | Lean 4 project (Lean 4.33.1, Mathlib): 76 results, standard axioms only, no `sorry`. Build with `lake build Erdos982`. |
| `lp_dual/` | The explicit dual for the no-share linear program: `dual24.json`, the exact checker `verify_exact.py`, the finite-n checker, the note with the proof, and a reviewer's report. |
| `lp_dual_independent_check/` | A second, independently written check of the same dual (grid checks, MILP for the minimum of F, brute force for n = 12 to 19). |
| `crosscap/` | SAT search code for cross-cap pairs (`gmin_iso_caps.py` and libraries) and the run records. |
| `small_n/` | SAT code for the sum conjecture, total surplus, Danzer-type polygons, pairing, seen, touch and matching rules, with results. |
| `matching/` | Matching test at n = 10: exclusion scripts and the list of near-miss patterns with the method that excludes each. |
| `shared_corner_exact/` | Exact (Gröbner basis) exclusion of the 207 "two 3-classes sharing a corner" patterns: 181 proved impossible, 26 open. |
| `run_records/` | One compressed file per run: the list of finished pieces with model counts and CPU time, and `MANIFEST.txt`. |

## How to read the claims

Each claim in the report carries a level: LEAN, PROVED, EXACT (SAT plus exact certificates, solver only), CONDITIONAL, NUMERICAL or REFUTED. Most computer results here have no proof logs; the n ≤ 12 verification of #982 elsewhere in this repository does.

## Known gaps

- The run "at least 19 good cross-cap pairs at n = 15" is unfinished: 112,966 of 115,975 pieces, no candidate found.
- The matching test at n = 10 has all pieces done; 625 of 4,261 candidate patterns were still in the numerical exclusion stage on 3 Dec 2026, and 26 shared-corner patterns have numerical exclusions only.
- Notes on the earlier kite-count route (Lemma M1, hub exclusion) are summarised in the report and register; the Lean files contain the formal statements.
- Paths inside scripts and logs refer to the author's machine. Scripts that used absolute paths now read `$ERDOS_ROOT`.

## Requirements

Python 3.9+, `python-sat`, `numpy`, `scipy`, `mpmath`; Singular for the algebraic exclusions; Lean 4 with Mathlib for `lean/`.

## Credits and AI use

See the last section of the report.
