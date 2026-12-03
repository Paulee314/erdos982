# #982 — explicit dual for the no-share LP

28 Nov 2026, cloud sandbox.

## Claim
For every n, the combinatorial no-share LP P(n) has value at most D·n², with

    D = 64547/240000 = 0.268946  <  5/18 = 0.277778      (24-bin dual, dual24.json)
    (12-bin dual: D = 32959/120000 = 0.274658, dual12.json)

No O(n) term. No angle facts are used.

Corollary (real convex polygons): surplus L <= D n^2 + sum over two-ended pairs of y(pair) <= D n^2 + 0.4905 Sh,
where Sh = number of pairs {a,t} rich at both ends (t in a class of size>=3 at a AND a in one at t).
So beating the bar 5n^2/18 needs Sh >= ~0.018 n^2 (weighted: sum_{two-ended} y > (5/18-D) n^2 = 0.00883 n^2).

## The LP P(n)
Vertices 0..n-1 in cyclic order. Columns: (a,S), centre a, S a set of other vertices, |S|>=3, weight w>=0.
Maximise sum w(|S|-2) subject to
- e({a,t}) : sum_{S at a, t in S} w + sum_{S at t, a in S} w <= 1     (pair rich at no more than one end)
- c(chord {x,u}, side) : sum over centres a on that side, classes S at a with x,u in S, of w <= 1   (one apex per chord side)
- the v(a,t) rows (one class per centre/vertex) are dropped; dropping rows only raises the value.

## The dual (weak duality)
Any y>=0 on pairs and z>=0 on chord-sides with cover(a,S) := sum_{t in S} y_{a,t} + sum_{x<u in S} z_{({x,u}, side of a)} >= |S|-2
for every column gives P(n) <= sum y + sum z.

Construction, with K=24, H=12, Q=10000, integers Y_0..Y_11 and Z_0..Z_23 in dual24.json:
- Y(q) = Y_j/Q for q in (j/K,(j+1)/K], j<H  (left-continuous step on (0,1/2]); y(p) = Y(min(p,1-p)) on (0,1).
- z(lambda) = Z_{floor(lambda K)}/Q on (0,1).
- y_{a,t} = y(((t-a) mod n)/n)   (well defined on the unordered pair because y(p)=y(1-p)).
- z on (chord {x,u}, side) = z(lambda), lambda = (number of steps along the arc on the OTHER side)/n.
Y and Z are nonnegative and nonincreasing; Z_0 > 0.

## Lemma 1 (every column is covered)
Fix (a,S); write p_i = ((t_i-a) mod n)/n, sorted 0<p_1<...<p_s<1. For i<j the arc of chord {t_i,t_j} away from a
has length p_j - p_i, so cover = sum_i y(p_i) + sum_{i<j} z(p_j-p_i).
Put point i in bin b_i = floor(p_i K) and let m_b = #points in bin b.
- y(p_i) >= E_{b_i}/Q where E_b = Y_b (b<H), Y_{K-1-b} (b>=H): for b<H, p in [b/K,(b+1)/K) gives Y_b, or Y_{b-1}>=Y_b at p=b/K;
  for b>=H, 1-p is in ((K-1-b)/K,(K-b)/K], value exactly Y_{K-1-b}.
- for b_i <= b_j: p_j - p_i < (b_j-b_i+1)/K, so floor((p_j-p_i)K) <= b_j-b_i and z(p_j-p_i) >= Z_{b_j-b_i}/Q (Z nonincreasing).
Hence Q(cover-(s-2)) >= F(m) := 2Q - Q s + sum_b m_b E_b + Z_0 sum_b C(m_b,2) + sum_{b<b'} m_b m_b' Z_{b'-b}.
verify_exact.py computes min F(m) over ALL m in Z_{>=0}^K exactly (integer branch and bound): it is 11/5000·Q > 0.
B&B soundness: bins are fixed one at a time; the bound for the unfixed bins is sum_b min_k [k(E_b-Q+c_b)+Z_0 k(k-1)/2]
(c_b = cross terms from fixed bins, cross terms among unfixed bins dropped, all >=0). This bound is nondecreasing in the
number k placed in the current bin, and the current bin's own term is convex in k, so stopping once its marginal is >=0
and the bound reaches the incumbent loses nothing. Z_0>0 makes every branch finite.

## Lemma 2 (objective)
sum_pairs y = (n/2) sum_{k=1}^{n-1} y(k/n) and sum_chordsides z = n sum_{k=1}^{n-1} z(k/n).
Z nonincreasing: sum_{k=1}^{n-1} z(k/n) <= n∫_0^1 z (right-endpoint sum). Y nonincreasing on (0,1/2]: sum_k y(k/n)
splits into two right-endpoint sums of Y over points q/n <= 1/2, each <= n∫_0^{1/2} Y, total <= n∫_0^1 y.
So sum y + sum z <= n^2 (½∫y + ∫z) = D n^2, D = sum(E)/(2QK) + sum(Z)/(QK) = 64547/240000.

## Corollary proof
Real polygon: put weight 1 on each actual distance class of size>=3. Then L = sum(|S|-2) <= sum_columns cover
= sum_rows dual × (row usage). Chord-side usage <= 1 (perpendicular bisector meets the convex boundary in <= 2 points);
pair usage is 1 unless the pair is two-ended, then 2. So L <= D n^2 + sum_{two-ended} y <= D n^2 + (Y_0/Q) Sh, Y_0/Q = 0.4905.

## Checks run
- verify_exact.py dual12.json / dual24.json: exact, both feasible, D as above.
- check_finite.py: independent check at actual grid points over ALL subsets (exact integers):
  dual12 at n = 12,13,17,20,24,25,30: all columns covered (max slack violation < 0), objective/n^2 0.247-0.264 <= D.
  dual24: see finite24.log.
- Numerics suggest the continuum optimum is about 0.263-0.264 (finite LP .2525 at n=42, 1/n fit ~.263); more bins
  tighten D toward that (cp48 run pending).

## Files
cp.py (cutting-plane search, float), round.py (round up to /Q), verify_exact.py (exact proof check),
check_finite.py (independent finite-n check), dual12.json, dual24.json, cp12.npz, cp24.npz, logs.

## Skeptic review (28 Nov, fresh skeptic, not Fable): HOLDS WITH CAVEATS
Own code throughout: model and dual condition correct (full unsymmetrised P(n) matches for n=6..10); binning exact at every
grid point/pair for n=3..300; min F(m) confirmed by a separate C branch and bound and a HiGHS MILP (dual24 min 11/5000 Q,
tight: lowering any entry by 30/Q breaks it); dual objective <= D n^2 for n=3..3000; all-subset checks pass up to n=100;
actual P(30) = 0.2484 n^2. Corollary correct. Caveats: assumes strictly convex position; margin small, so any edit of
dual24.json needs re-verifying; the wider link from L to the #982 bar was not checked. See skeptic_report.md.
The 48-bin run was stopped unfinished (low value: would move D from .269 toward ~.265).
