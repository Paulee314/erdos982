# Skeptic report: v5_dual (no-share LP dual, D = 64547/240000), 28 Nov 2026

**Verdict: HOLDS WITH CAVEATS.** I found no counterexample. The caveats are about scope, not errors (see 7).
All my code is in skeptic_scripts/ and is independent of cp.py, verify_exact.py and check_finite.py.

## 1. LP model and dual feasibility: correct
- Column (a,S) has coefficient 1 in e({a,t}) for each t in S, and 1 in exactly one chord-side row per pair of S (distinct
  pairs are distinct chords). So the dual condition is exactly cover(a,S) >= |S|-2, and weak duality gives P(n) <= sum y + sum z.
- Chord side: going forward from a, the points t_i come before t_j, so the arc t_i -> t_j avoids a and has length p_j-p_i.
  Each (chord, side) is the directed arc x -> u opposite the apex, so z depends only on the row, never on which apex uses it. y(p)=y(1-p),
  so y is well defined on unordered pairs.
- Independent check: I built the full, unsymmetrised P(n) with every column (rows indexed by unordered pairs and directed
  arcs). For n=6..10 it equals my rotation-symmetrised column-generation LP exactly.

## 2. Lemma 1 binning: correct, including the boundaries
- For b<H the bin lies inside [0,1/2). At p=b/K the left-continuous Y gives Y_{b-1}>=Y_b. For b>=H, 1-p lies in ((K-1-b)/K,(K-b)/K],
  and p=1/2 (n even) falls in bin H with value Y_{H-1}, as it should. z uses floor and Z is nonincreasing, so z(p_j-p_i) >= Z_{b_j-b_i}.
- Direct exact check at every grid point and every pair, for all n=3..300 and both duals: 0 violations.
  I also confirmed that E_b equals the infimum of y over each bin (dense rational sampling).

## 3. Exact min F(m) over all of Z_{>=0}^K: confirmed
- fmin.c is my own int64 branch and bound with a different method from theirs. It fixes bins outside-in, so the unfixed bins always
  form an interval [lo,hi]. Cross terms inside that interval are bounded below by Z_{hi-lo}(C(r,2) - sum C(k,2)), and the bound
  minimises over the total r with a greedy step (convex in r). Results: **dual24 min F = 22 (= 11/5000 Q); dual12 min F = 44.**
  Both agree with NOTE.
- MILP cross-check (HiGHS, unary linearisation, per-bin caps proved from the separable bound), using a third method:
  dual24 optimum 22 at a different argmin [bins 2,9,16,17]; dual12 optimum 44. Both proved optimal with gap 0.
- I validated fmin.c against brute force on 300 random small instances (K=2,4,6): 0 mismatches.
- Tightness: lowering any single Y_j or Z_j by 30/Q makes min F negative (-7 to -94). The certificate is tight but valid,
  and the check is not vacuous. I found no m with F(m) < 0.

## 4. Lemma 2 objective: correct
- The right-endpoint argument holds (Z is nonincreasing on (0,1); Y is nonincreasing on (0,1/2], with two half-sums).
  sum Y + sum Z = 64547 (K=24) and 32959 (K=12), which matches D.
- Exact check: the formula matches direct enumeration of pairs and chord-sides for n<=80, and obj <= D n^2 holds for every
  n=3..3000 for both duals. The maximum obj/n^2 is 0.268855 (dual24, n=2977) < D = 0.268946.

## 5. Finite-n checks: all pass
- Exact search over ALL subsets S at centre 0 (my own C B&B; brute-force verified for n<=18):
  - dual24: min Q(cover-(s-2)) >= 22 for every n=8..30, odd n 31..79, and n=80, 90, 100.
  - dual12: >= 44 for n=13..30 (several values) and n=31..70 (step 3).
  The minima reach exactly 22 and 44, which matches the min F values from check 3.
- The actual LP P(n), solved by column generation with exact pricing over all subsets (not capped at |S|<=5)
  and a certified upper bound obj/(1-eps):
  n=11..30 all satisfy P(n) <= dual24 grid objective <= D n^2, and the same holds for dual12.
  Examples: P(30)=223.598 (0.24844 n^2) against dual objective 230.49 and D n^2 = 242.05; P(20)=96.385; P(25)=153.433.

## 6. Corollary: correct
- With weight 1 on each distance class of size >=3, L = sum(|S|-2) <= sum of covers = sum over rows of dual x usage.
- Pair usage: t lies in at most one class at a and a in at most one class at t, so usage is <=2, and equals 2 only for two-ended pairs.
- Chord-side usage: an apex lies on the perpendicular bisector of xu. That line crosses line xu only at the midpoint M, and M is in
  the closed polygon. So the line meets the boundary once on each side of xu, and each side holds at most one vertex. If xu is an
  edge, M is on the boundary but is not a vertex. So usage is <=1. The v rows carry no dual, so they are irrelevant.
- max y = Y_0/Q = 0.4905 holds because Y is nonincreasing. (5/18 - D)/0.4905 = 0.01801, so the bar needs Sh >= 0.018 n^2. Arithmetic checked.

## 7. Caveats (none breaks the claim)
- The corollary assumes strictly convex position (no three vertices collinear), which is the standard setting for #982.
- The certificate margin is small: 22/Q = 0.0022 per column. It is exact-integer verified, so this is no problem, but any
  re-rounding or editing of dual24.json must be re-verified.
- The result is about the relaxation. The true no-share LP value appears to be about 0.248-0.25 n^2 at n<=30, below D.
  So the gap to 5/18 that the corollary leaves (weighted two-ended sum > 0.00883 n^2) is only as strong as P(n) is as a model.
  Lowering L further needs geometric input beyond the pair and chord-side rows; this dual cannot supply it.
- I did not check the wider argument that turns L and the bar 5n^2/18 into the #982 statement.
