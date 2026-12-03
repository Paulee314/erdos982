---
title: "Erdős Problem #982: partial results, computational evidence, dead ends and the open step"
author: "Paul J. Lee (Memento Capital LLC, Houston). ORCID 0009-0009-4808-6177"
date: "Status report, 3 December 2026 (revised the same day: final counts in Section 6.2)"
---

## Summary

Erdős Problem #982 asks whether every convex polygon with n vertices has a vertex that sees at least ⌊n/2⌋ distinct distances to the other vertices. The best published lower bound is (13/36 + 1/22701)n (Nivasch, Pach, Pinchasi, Zerbib 2013); a 2026 preprint of Kominers claims 13/36 + 3/5270.

This report does **not** solve the problem and does **not** improve the record. It collects everything found in about four weeks of work (8 November to 3 December 2026), so that others do not have to repeat it:

1. An exact identity (the *surplus ledger*) that turns the problem into bounding one quantity, the total surplus ΣL, and a list of 76 supporting results checked in Lean 4.
2. A proved bound for a combinatorial relaxation: the "no-share" linear program has value at most 0.26895 n² for every n, below the level 5n²/18 that corresponds to the record. It becomes a new record only if a second quantity (pairs "rich at both ends") is bounded, which is open.
3. Exact computer results for small n (sum conjecture for n ≤ 11, surplus maxima, cross-cap counts, matching rules).
4. Refuted conjectures with their counterexamples, methods that provably cannot reach the goal, and the searches that found nothing.

Every claim is labelled with how it was checked. The labels matter: most computer results are "solver only" (no proof logs), and several arguments were checked only by AI reviewers, not by a human referee.

**Levels used below.** LEAN: formalised, standard axioms, no `sorry`. PROVED: full written argument, not formalised. EXACT: decided by SAT plus exact certificates, solver only. CONDITIONAL: proved given a stated input. NUMERICAL: floating point or high precision evidence. REFUTED: false, with a counterexample.

## 1. Setting and notation

P is a strictly convex polygon with n vertices. For a vertex a, d(a) is the number of distinct distances from a to the other vertices and K = max d(a). Group the other n - 1 vertices into classes by distance from a. Let s1(a) be the number of classes of size 1 and define the **surplus**

L(a) = sum over classes of size s ≥ 3 of (s - 2).

A pair {x, y} has an *apex* z if |zx| = |zy|. A pair with two apexes is a *kite*; B2 is the number of kites. A *hub* is a vertex that sees many vertices at one distance.

## 2. The surplus ledger (LEAN)

For every vertex,

d(a) = (n - 1)/2 + (s1(a) - L(a))/2.

Consequences, all in Lean (`ledger`, `surplus_bound`, `exists_vertex_surplus`):

- For any set H of h vertices, K ≥ (n - 1)/2 - Σ_{a∉H} L(a) / (2(n - h)). So total surplus o(n²) off o(n) hubs would give n/2 - o(n).
- #982 holds at any vertex with s1 ≥ L (up to parity). A counterexample needs L(a) > s1(a) at every vertex.
- The Erdős-Fishburn sum conjecture Σ d(a) ≥ C(n,2) is equivalent to ΣL ≤ Σs1.
- **Where the record sits.** With H empty, ΣL ≤ c·n² gives K ≥ (1/2 - c/2)n. The classical bound 13n/36 corresponds to c = 5/18 ≈ 0.27778; beating Kominers' preprint needs c < 0.27664. Counting isosceles triangles alone cannot give c below 5/18.

The identity is elementary and was not found in print. It makes quantitative the old observation of Erdős that a counterexample needs three equidistant vertices at every vertex (Danzer's nonagon, the Fishburn-Reeds 20-gon).

**Gap decomposition (PROVED, numerically checked on 23 polygons).** List each class at a in boundary order; all consecutive pairs except one of largest gap are *secondary*. Then L(a) equals the number of secondary pairs at a, and for each gap g there are at most n secondary triples of gap g (a chord has at most one apex on each side). So surplus carried by adjacent pairs is at most n in total, and if all secondary pairs have gap at most G then K ≥ (n - 1)/2 - G/2. The open step is to bound secondary pairs that are not polygon edges.

## 3. Results in Lean (76 results, Lean 4.33.1 with Mathlib)

- Reduction K ≥ (n - 1)/2 - B2/(3n); at most 2 apexes per pair, on opposite sides of the chord; two circles share at most 2 points.
- Pencil lemmas and **Theorem B**: kites whose mirror line passes through one of k given points number at most (n/3)(n + 4k² - 2k).
- **Lemma M**: circles through at least K vertices each, with K² ≥ 4n, carry at most 2n incidences in total (sharp form: S(K² - 2n) ≤ nK²).
- **Captured kites**: kites lying on a circle through at least C√n vertices number at most n²/(3(1 - 2/C²)).
- **Heavy axis theorem**, Lemmas A, C, D (rigidity and counting of equal-distance quadruples, at most 3n³), hub exclusion.
- **Stability zone**: points within 1 ± ε of a circle with pairwise distances at least s and 8ε(1 + ε) < s²(1 - ε) have no three equidistant from a fourth, so every point sees at least (n - 1)/2 distances. Convexity is not used. (The exact threshold s² > 8ε is PROVED but not in Lean; the two-ring polygons of Erdős and Fishburn lie exactly on it.)
- Non-vacuity: an explicit integer pentagon satisfies all hypotheses.

Proved, not in Lean: contacts of the minimum enclosing circle are never "middles" (Lemma M1); distances from such a contact increase along arcs of at most π; two contacts imply #982 at a contact; a big-class lemma (a class of size ≥ 0.8n lies in one cap); the wedge inequality (if |ax| = |ay| then ∠xay ≥ π - 2α, with α the angle at y between ya and the polygon edge on x's side).

## 4. The no-share linear program (PROVED, exact integer certificate)

Consider the LP P(n): variables w(a, S) ≥ 0 for a vertex a and a set S of at least 3 other vertices; maximise Σ w·(|S| - 2) subject to

- (pair rows) each pair {a, t} is used at most once in total, by a class at a containing t or a class at t containing a;
- (chord-side rows) for each chord {x, u} and each side, classes containing x and u centred on that side have total weight at most 1.

**Theorem.** P(n) ≤ D·n² for every n, with D = 64547/240000 ≈ 0.268946.

Proof method: an explicit dual solution given by two step functions with 24 bins (file `dual24.json`). Feasibility reduces to F(m) ≥ 0 for all integer vectors m of bin counts, where F is an explicit quadratic; the exact minimum is 22/10000 > 0. The objective is bounded by monotonicity of the step functions. Checked three ways with independent code: an integer branch and bound, a second branch and bound in C, and two MILP formulations (minimum 22 in each); brute force over all subsets for n = 12 to 19; objective checked for every n up to 3000.

**Corollary for real polygons.** Putting weight 1 on every actual distance class of size at least 3 satisfies the chord-side rows (a perpendicular bisector meets the boundary once on each side) and violates a pair row only for pairs *rich at both ends* (t lies in a class of size ≥ 3 at a and a in one at t). Hence

ΣL ≤ 0.26895 n² + 0.4905 · Sh, Sh = number of pairs rich at both ends.

With the ledger: if Sh ≤ 0.0157 n² then K exceeds Kominers' bound, and if Sh = o(n²) then K ≥ 0.3655 n. **Bounding Sh is open**; this is the single missing step on this route. The true value of P(n) appears to be near 0.25 n² (0.2484 n² at n = 30), so the constant can be improved slightly with more bins.

## 5. Conditional results

- **Few circles.** If the vertices lie on k = o(n^{2/9}) circles (with the at most k vertices that are centres placed in the hub set), some vertex sees n/2 - o(n) distances. More precisely ΣL ≤ C(k^{9/7} n^{12/7} + k² n^{3/2}) for concentric circles. Conditional on Theorem 1.4 of Solymosi and Zahl (2024) in the form its proof gives. The concentric case is written out with an exact test excluding additive structure; for arbitrary circles one exceptional locus is not excluded (modular evidence only). Every tight polygon we know lies on one or two concentric circles, so those shapes cannot be scaled into a counterexample to n/2 - o(n).
- K ≥ 7n/18 if a residual kite count R is o(n²); K ≥ 5n/12 if a residual R' (after hub exclusion) is o(n²); K ≥ (5n - 4)/12 if B2 ≤ n(n - 2)/4 (the last in Lean). In every known family R = Θ(n^{1.5}).

## 6. Exact small-n results (EXACT, solver only unless stated)

All use one SAT encoding of the cyclic order and equal-distance pattern, with angle lemmas verified by exact rational certificates, and algebraic (Gröbner basis) exclusion of the few remaining patterns.

| Statement | Range | Notes |
|---|---|---|
| #982 itself | n ≤ 13 | published earlier (repository v1.0), with proof logs for n ≤ 12 |
| Sum conjecture Σd ≥ C(n,2) | n = 8, 9, 10, 11 | beyond n ≤ 7 in print; equality cases found: regular polygons, two-ring decagon |
| Maximum total surplus S(n) | S(5..9) = 3, 4, 6, 7, 9 | reproduced with a second solver and an independent encoding |
| No polygon with 3 equidistant at every vertex | n ≤ 8 | exists at n = 9 (three concentric triangles, Danzer type) |
| No polygon with surplus ≥ 2 at every vertex | n ≤ 12 | pure UNSAT; n = 12 single run |
| Max isosceles triangles I(6..10) | 20, 29, 38, 50, 64 | |
| B2max(6, 9, 10) = 6, 14, 20; B2max(12) in [30, 33] | | |
| M1(n) = max(ΣI - max I), n = 5..9 | 8, 14, 19, 27, 32 | n = 9 confirmed with two solvers |
| "Touch" rule (below) | n ≤ 12 | n = 12 by a second, independent encoding |

### 6.1 Cross-cap pairs

The published method uses only pairs inside one cap of the minimum enclosing circle. A positive fraction of *good* cross-cap pairs (at most one apex) would raise the bound: δn² extra good pairs beat the record once δ > 0.00013 (NPPZ) or 0.0017 (Kominers). With three equal caps and the contacts as vertices:

| n (caps) | cross-cap pairs | proved good | status |
|---|---|---|---|
| 9 (4,4,4) | 18 | at least 7 (maximum bad exactly 11) | EXACT, two independent encodings |
| 12 (5,5,5) | 36 | at least 13 (maximum bad exactly 23) | EXACT, two independent encodings |
| 15 (6,6,6) | 60 | "all 60 bad" impossible | EXACT, 115,975 pieces |
| 15 (6,6,6) | 60 | at least 19 good | **UNFINISHED**: 112,966 of 115,975 pieces (97.4%), no candidate found; stopped 2 Dec 2026 for cost |

The values 7, 13, 19 fit a straight line as well as a fixed share, so these data do not decide whether the forced number of good pairs is quadratic. Deciding it at n = 15 needs "at least 21 good" or a configuration with 41 bad pairs, both beyond our compute. Structural findings: the count at n = 9 needs the 60° family, the quadrilateral inequality and the cap lemma together; minimal forbidden sets are not of bounded size (all 27 middle pairs at n = 18; 35 of 48 at n = 21). **Negative result (PROVED):** charging over fixed forbidden configurations certifies at most N/s good pairs (O(1)), and averaging over sub-polygons fails because a pair stays bad in a sub-polygon only if both apexes survive. A working argument must count configurations together with their apexes.

### 6.2 Pairing and matching rules for the sum conjecture

- Pairing rule ("each unit of surplus is matched to a once-only distance seen by a member of its class"): held on 577 library polygons, **REFUTED** at n = 8 by five octagons built on a rhombus of two equilateral triangles.
- "Seen" rule (someone sees a member of the class at a once-only distance): no failure on 582 polygons; single-class form EXACT for n ≤ 8; n = 9 incomplete (126 unresolved patterns).
- "Touch" rule: EXACT for n ≤ 12. No proof for all n; any proof needs angle facts.
- Two-unit matching test (can two units of surplus be forced to share one payment): impossible for n ≤ 9 (EXACT). At n = 10 all 10,743 pieces are done with no realised polygon. The search left 4,261 candidate patterns, and every one has now been excluded: 3,026 exactly (Gröbner bases) and 1,235 numerically (no real solution of the equalities with the corners kept apart; evidence, not proof). 3,819 of the patterns contain the same rhombus of two equilateral triangles. Of the 442 that do not, 207 were classified as "two 3-classes sharing a corner": 181 of those are proved impossible by exact Gröbner certificates on at most 8 corners, without convexity, and 26 are excluded numerically only. The supplementary note has the argument for the rhombus case. Three-unit test: impossible for n ≤ 8.

## 7. Refuted claims (do not re-propose)

| Claim | Counterexample |
|---|---|
| Some contact of the minimum enclosing circle always has few isosceles triangles (T) | Reuleaux polygons |
| In the case "every vertex has three equidistant others", a contact has slack | C3-symmetric 12-gon; D3-symmetric 15-gon |
| Far-side coincidences at a contact are bounded; at most 2 far vertices per class | realised 10-gon; C3 12-gon; Fishburn-Reeds 20-gon |
| Σ_p Z_p ≤ n⌊(n - 1)/2⌋ | octagons with Z = (5,3,5,3,5,3,5,3) |
| The fan maximises the kite count | regular 10-gon (20 > 19) |
| Heavy kite axes must cross as chords; axes of load ≥ t number ≤ Cn/t; N_t ≤ n - t at t = 1 | exterior pencils; regular polygon; fan |
| Double axes lie in O(1) pencils; the number of double axes is O(n) | Reuleaux N-gon; a three-scale family with 0.145 n^{1.5} |
| Local surplus lemmas ("at most 2 of 3 pairs of a triple have a second apex", "a middle point sees the centre at a one-off distance") | explicit polygons |
| Total surplus is at most about 2n | Edelsbrunner-Hajnal; hub family n - 3 + ⌊(n - 1)/3⌋ |
| A unimodal vertex always exists | Erdős-Fishburn 1995; regular odd polygons |
| The pairing rule (Section 6.2) | five octagons |
| Angle axioms raise the LP value only at hubs | flat ellipse family from n = 34 |
| A modular Gröbner result {1} is a proof over ℚ | false for inhomogeneous ideals |

## 8. Ceilings: sound methods that cannot reach the goal

| Method | Best possible | Reason |
|---|---|---|
| Choosing a contact vertex of the enclosing circle | n/3 | Reuleaux polygons |
| Counting isosceles triangles with good edges inside caps (all published bounds) | 13/36 + small ε | cross-cap pairs are never used |
| Hub exclusion plus kite counts | 5n/12 | discards about n²/4 apex-less pairs |
| Surplus bounded through an isosceles count | ΣL ≤ n²/3 at best 5n²/18 | that is the 13n/36 profile |
| Wedge (angle) inequalities alone | nothing below n²/3 | an unrealisable pattern on the regular polygon satisfies all of them |
| Single-vertex convexity | nothing | allows any pattern of equal radii |
| Pure pattern (SAT) axioms | not enough alone | n = 12 needed an algebraic step |
| Elekes-Szabó directly | needs vertices on a bounded-degree curve | works for few circles |
| Any argument stable under tiny perturbations | blocked (NUMERICAL) | parabolic two-cluster near-polygons with near-surplus 0.049 n² |
| Charging over fixed cross-cap configurations | O(1) good pairs | Section 6.1 |

## 9. Searches that found nothing

Symmetric (C3, D3) hunts for n = 9 to 21; annealing and high-precision searches maximising light kites, the residuals R and R', apex balance and surplus (all bests fall with n or reduce to a hub plus an arc); a census of tight polygons in structured families (odd n: only the regular polygon; even n: regular, regular ± a point, two-ring, hybrids); greedy growth one vertex at a time (a new vertex hides from only 2 to 5 existing ones); overlay tests on tight polygons (they are locked); a brute-force probe of about 350 million convex 9-subsets. These are evidence only: float searches cannot build many exact coincidences.

## 10. Open problems, in order of usefulness

1. **Bound the pairs rich at both ends:** Sh ≤ 0.0157 n² (or o(n²)) for convex polygons. With Section 4 this gives a new record.
2. Bound secondary class pairs of gap at least 2 (Section 2): o(n²) gives n/2 - o(n).
3. Decide whether the forced number of good cross-cap pairs is quadratic (Section 6.1), by a proof that counts configurations with their apexes.
4. The exceptional locus for arbitrary circles in the few-circles theorem.
5. A proof of the touch rule or the two-unit matching rule for all n; n = 12 of the sum conjecture.
6. The two-sided parabolic two-cluster model: can both clusters be rich?

## 11. Verification, limits and reproducibility

- Lean: full build, standard axioms only. The formal statement of convexity matches the one in google-deepmind/formal-conjectures.
- SAT results are solver only except n ≤ 12 of #982 (DRAT proofs, checked). Angle certificates are exact rationals and were re-verified by separate checkers. Algebraic exclusions use Singular over ℚ.
- Not refereed by a human. Internal checks were second runs with different solvers or encodings, and reviews by other AI models, which found and fixed several errors recorded in the log.
- Third-party statements used but not verified by us: Solymosi-Zahl Theorem 1.4 and Raz-Sharir-de Zeeuw Proposition 2.5 (cited as published); Kominers' preprint (unrefereed); the claimed disproof of Erdős #96/#97 by Kruer, Kohlmeyer and Price (unrefereed, not used in any proof here).
- Code, data, certificates and the full attempts register are in the repository github.com/Paulee314/erdos982 .

**Use of AI tools.** The author directed the work and made the decisions. Anthropic's Claude models wrote the search and verification code, ran the computations, wrote the Lean formalisation and tested conjectures. A second Claude workspace produced the cross-cap SAT replication, the few-circles note, the rhombus note and the LP dual, which were then re-checked independently. Other models (Anthropic, Google, xAI) were used as reviewers of statements and code.

## References

- P. Erdős, On sets of distances of n points, Amer. Math. Monthly 53 (1946).
- L. Moser, On the different distances determined by n points, Amer. Math. Monthly 59 (1952).
- P. Erdős, P. Fishburn, Multiplicities of interpoint distances in finite planar sets, Discrete Appl. Math. 60 (1995) 141-147.
- P. Fishburn, J. Reeds, Unit distances between vertices of a convex polygon, Comput. Geom. 2 (1992).
- A. Dumitrescu, On distinct distances from a vertex of a convex polygon, Discrete Comput. Geom. 36 (2006).
- G. Nivasch, J. Pach, R. Pinchasi, S. Zerbib, The number of distinct distances from a vertex of a convex polygon, J. Comput. Geom. 4 (2013).
- S. D. Kominers, A (slightly) stronger lower bound on the number of distinct distances from a vertex of a convex polygon, preprint, 2026.
- J. Solymosi, J. Zahl, Improved Elekes-Szabó type estimates using proximity, J. Combin. Theory Ser. A 201 (2024); arXiv 2211.13294.
- O. E. Raz, M. Sharir, F. de Zeeuw, Polynomials vanishing on Cartesian products: the Elekes-Szabó theorem revisited, Duke Math. J. 165 (2016).
- A. Aggarwal, On isosceles triangles and related problems in a convex polygon, arXiv 1009.2218.
- H. Edelsbrunner, P. Hajnal, A lower bound on the number of unit distances between the vertices of a convex polygon, J. Combin. Theory Ser. A 56 (1991).
