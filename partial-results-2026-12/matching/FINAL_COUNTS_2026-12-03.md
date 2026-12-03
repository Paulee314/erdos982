# Two-unit matching test at n = 10: final counts (3 December 2026)

The SAT search covered all 10,743 pieces and realised no polygon. It left 4,261 distinct candidate patterns that
order and angle facts could neither realise nor exclude. Each was then excluded separately.

| Batch | Patterns | Excluded exactly | Excluded numerically only |
|---|---|---|---|
| First 2,675 (list in `match_n10_nearmisses.txt`) | 2,675 | 1,884 by `killsurv.py`, plus 181 shared-corner patterns by `../shared_corner_exact/` = 2,065 | 610 (584 with a rhombus, 26 shared-corner) |
| Last 1,586 (`newchk_*` files) | 1,586 | 961 by `killsurv.py` (103 with no configuration at all, 858 with real solutions of the sub-system but none convex) | 625 by `realize_sep.py` (smallest residual 0.0078) |
| Total | 4,261 | 3,026 | 1,235 |

Notes.

- "Exactly" means a Gröbner basis computation over the rationals (with the square root of 3 adjoined for the rhombus).
  "Numerically" means that least squares from 120 to 200 starting points found no real solution of the equalities with
  all corners at least 0.1 apart. That is evidence, not a proof.
- 3,819 patterns contain a rhombus of two equilateral triangles (2,468 in the first batch, 1,351 in the last).
  442 do not (207 and 235). The 207 were classified as "two 3-classes sharing a corner"; the 235 were not classified
  and are among the 625 numerical exclusions.
- In `match_n10_nearmisses.txt` the 207 shared-corner patterns are still marked numerical. The exact results for 181 of
  them are in `../shared_corner_exact/`; the 26 without an exact certificate are listed in `shared_corner_open26.txt` there.
- `newchk_2026-12-03.out.gz` is the output of `killsurv.py` on the last 1,586 patterns; `newchk_rest_2026-12-03.out`
  is the output of `realize_sep.py` on the 625 it could not decide.
