---
title: "Erdős Problem #982: four partial arguments in more detail"
author: "Paul J. Lee (Memento Capital LLC, Houston). ORCID 0009-0009-4808-6177"
date: "Supplement to the status report of 3 December 2026"
---

## What this note is

The status report mentions four pieces of work in a sentence or two each. This note gives the argument behind each one: what was proved, how it was checked, and the exact point where it stops. None of them solves the problem. They are written down so that the next person can start from that point instead of rediscovering it.

| Section | Subject | Where it stands |
|---|---|---|
| 1 | Points on few concentric circles | A theorem, conditional on one published result |
| 2 | The touch rule | True for n ≤ 12 by exact computation; no general proof |
| 3 | The rhombus case of the matching rule | Reduced to one remaining case; open |
| 4 | Good pairs across caps | Which facts force them, and why local arguments fail |

Notation is that of the report. For a vertex a, the other vertices fall into *classes* by their distance from a. The number of classes is d(a), the number of classes of size 1 is s1(a), and the *surplus* L(a) is the sum of (s − 2) over the classes of size s ≥ 3. The ledger identity

d(a) = (n − 1)/2 + (s1(a) − L(a))/2

says that surplus is what pulls a vertex below n/2, and classes of size 1 are what push it back up.

## 1. Points on few concentric circles

**Theorem A.** Let P be a set of n points on k concentric circles ("rings") with centre O. Then, summing over the points a ≠ O,

ΣL(a) ≤ C (k^9/7^ n^12/7^ + k² n^3/2^)

for an absolute constant C. Consequently some point sees at least (n − 1)/2 − C′ (k^9/7^ n^5/7^ + k² n^1/2^) distinct distances, which is n/2 − o(n) as long as k = o(n^2/9^). Convexity is not used.

*Why it is worth having.* Every extremal polygon we know, such as the regular polygons and the two-ring polygons of Erdős and Fishburn, lies on one or two concentric circles. The theorem says that this whole type of construction cannot be stretched into a counterexample to n/2 − o(n).

**Step 1: surplus comes from pairs on different rings.** Fix a ≠ O. A circle centred at a is not one of the rings, so it meets each ring in at most two points. A class of size s at a therefore contains at most s/2 pairs that lie on a single ring, and at least s(s − 2)/2 ≥ s − 2 pairs that lie on two different rings. So ΣL is at most the number of triples (a, x, y) with x and y on different rings and |ax| = |ay|. (If O is itself one of the points, it adds at most one unit to each L(a), which does not change the bound.)

**Step 2: one cubic for each triple of rings.** Take a on a ring of radius 1 and x, y on rings of radii p ≠ q. Write the three points as u, pv and qw, where u, v, w are complex numbers of modulus 1. The condition |ax| = |ay| becomes

G(u, v, w) = u²(qv − pw) + (p² − q²) uvw + vw(qw − pv) = 0.

G is irreducible over the complex numbers: it is a quadratic in u whose discriminant is vw times a quadratic form divisible by neither v nor w, so the discriminant is not a square. The substitution t = tan(θ/2) on each ring turns G into a real polynomial F of degree 2 in each of three real variables. F is still irreducible, and the triples of Step 1 are exactly the zeros of F on a product of three finite sets of real numbers.

**Step 3: the outside result.** Solymosi and Zahl (2024, Theorem 1.4) bound the number of zeros of such a polynomial on a grid A × B × C with |A| ≤ |B| ≤ |C| by

c ((|A||B||C|)^4/7^ + |B||C|^1/2^),

provided F is irreducible, depends on all three variables, and has no *additive structure*. Additive structure means that near almost every point the surface F = 0 can be rewritten as φ~1~(x) + φ~2~(y) + φ~3~(z) = 0.

**Step 4: G has no additive structure.** If it had, then along the surface G = 0 the ratio of partial derivatives G~v~/G~w~ would be a function of v alone times a function of w alone. Take the logarithm of that ratio and differentiate along the surface, once in v and once in w: the result, call it T, would be zero. Write T as a fraction N/D of polynomials. Since G is irreducible, G would have to divide N. An exact computation with p and q kept as symbols shows that it does not. The remainder of N on division by G is

−2 p² q² v³ w³ (p − q)(p + q)(pw − qv)² · R(u, v, w),

and one coefficient of R is exactly p³q⁶, so the remainder is a non-zero polynomial for all positive p ≠ q. The same code correctly reports "additive" on surfaces known to be additive, such as u + v + w = 1 and uvw = 1. We repeated the computation from separate code, again with p and q symbolic, and obtained the same factorisation (`few_circles_check/` in the repository).

**Putting it together.** Apply Step 3 to every triple of rings and add up. If ring m carries n~m~ points, Hölder's inequality gives Σ(n~l~ n~i~ n~j~)^4/7^ ≤ (Σ n~m~^4/7^)³ ≤ k^9/7^ n^12/7^, and the second terms add up to at most 3k² n^3/2^. The ledger identity turns this bound on ΣL into the bound on distances.

**What "conditional" means here.** The theorem of Solymosi and Zahl is used in the form its proof establishes. The printed wording of its additive exception is broader and, read literally, would empty the theorem of content; the intended meaning is the form given in Step 3. Both readings were checked to fail for G. We did not audit the proofs in the two papers the argument rests on (Solymosi and Zahl, Section 3; Raz, Sharir and de Zeeuw, Proposition 2.5), and we did not compare the journal version of the first with its preprint.

**Arbitrary circles.** For k circles in any position the same bound holds, with the vertices that are centres of circles set aside as hubs, provided no triple of the circles lies in a certain exceptional algebraic set. Irreducibility is proved for every pair of distinct circles. Additive structure was excluded exactly at twelve random rational configurations and at seven special ones (equal radii, collinear centres, tangent circles and similar). What is missing is a proof that the exceptional set contains no real configuration at all. That is a finite computation which we could not finish: of its 16 cases, 15 are empty modulo the prime 32003, and the main case did not finish in seven hours by any of three methods. Until it does, the general statement is "true outside a set that may well be empty".

## 2. The touch rule

*Background.* The sum conjecture of Erdős and Fishburn, Σd(a) ≥ n(n − 1)/2, is by the ledger identity the same as ΣL ≤ Σs1: every unit of surplus is paid for by a class of size 1. The natural way to prove it is a rule that hands each unit of surplus a payment of its own. The strongest such rule is false (the octagons that refute it are in Section 6.2 of the report). The touch rule is the weakest local version, and it is still standing.

Call an ordered pair (x, y) *once-only* if y is the only vertex at its distance from x.

**Touch rule.** If three vertices a, b, c are equidistant from a vertex p, then some once-only pair has at least one of its two vertices among p, a, b, c.

**What is established.** The rule holds for every n ≤ 12. Up to n = 9 the search finds no candidate pattern at all. From n = 10 candidates appear, and each is excluded by an angle argument with an exact rational certificate: 7 candidates at n = 10 and 343 at n = 11 in our encoding, and 2,028 exclusions at n = 11 and 71,352 at n = 12 in a second encoding written separately. The case n = 12 rests on the second encoding alone.

**A counterexample would be rigid.** Suppose the rule failed for p, a, b, c. Then none of the four sees any vertex at a once-only distance, and none of them is seen at a once-only distance by anyone. Putting s1 = 0 into the ledger identity gives d(w) = (n − 1 − L(w))/2 for each of the four, so L(w) has the same parity as n − 1. For even n this means that each of a, b and c is itself the centre of three equidistant vertices. For odd n it means that p carries at least two units of surplus.

**Why there is no short proof.** Three findings narrow down where a proof would have to work.

1. *Order alone is not enough.* Take only the facts about which distances are equal or larger: a chord has at most one apex on each side, two circles share at most two vertices, and the quadrilateral inequality. With these alone, "counterexample" patterns already exist at n = 8, where the rule is true. They die only when angles are used. In one of them the triangles v~2~v~3~v~4~ and v~4~v~5~v~6~ are equilateral and v~2~v~4~v~6~ is isosceles with its base longer than its legs, so the three angles at v~4~ add up to more than 60° + 60° + 60°, which cannot happen at a convex corner.
2. *The contradiction is not at p.* In a first run of the second encoding at n = 10, all 326 minimal angle obstructions avoid p entirely, and they come in 150 different shapes. In our own 350 candidates, deleting every equality at p leaves 322 of them still impossible. So an argument about the circle around p cannot finish alone, and there is no single obstruction to turn into a lemma.
3. *No rule selects the paying pair.* A proof must point to a specific once-only pair, and each natural choice fails for a concrete reason. A viewer among p, a, b, c fails on the octagons mentioned above, where all four have s1 = 0 and the rule is saved from outside. "The farthest vertex" and "the nearest vertex" fail because one more vertex placed on the relevant circle pairs the distance off, and nothing forbids placing it.

The parity fact suggests a descent for even n, from p to one of a, b, c and onward. We tested it on the 350 candidates. In every one the vertices untouched by a once-only pair are exactly p, a, b, c, and none of a, b, c is the centre of a second such quadruple, so the descent has nothing to grip. Induction on n is not available either, because deleting or adding a vertex can create or destroy once-only pairs. The realistic danger for the rule is a symmetric family at sizes beyond the reach of the search, which is how several earlier lemmas in this project failed (report, Section 7).

## 3. The rhombus case of the matching rule

*Background.* A *payment* for a class is an ordered pair (v, m) in which m belongs to the class and m is the only vertex at its distance from v. The two-unit matching test asks whether two units of surplus can ever be left with a single payment between them. Up to n = 9 they cannot. At n = 10 the search again found no polygon, but it left 4,261 patterns that order and angle facts could neither realise nor exclude. All of them were then excluded one at a time: 3,026 by exact algebra and 1,235 numerically. Of the 4,261, 3,819 contain the same object, a rhombus made of two equilateral triangles. It is the configuration that refutes the strongest pairing rule.

Name the rhombus T~1~, A, T~2~, B in cyclic order, with A and B the two centres and T~1~, T~2~ the tips. A and B each see the other three vertices at distance 1, which makes two units of surplus. In the near misses the only payment is T~2~ seeing T~1~.

**Conjecture.** In any convex polygon that contains such a rhombus, at least two payments have their target in the rhombus.

**What is proved.** Three facts about the other vertices of the polygon.

- *Where they are.* Each lies beyond one of the four edges of the rhombus, in the half-strip between the lines of the two neighbouring edges.
- *How far they are.* Write a vertex v beyond the edge AT~2~ as v = A + α(T~2~ − A) + β(A − T~1~) with 0 < α < 1 and β > 0. Then |vT~1~|² − |vB|² = 2α + β and |vB|² − |vT~2~|² = α + 2β. So the opposite tip is always the farthest rhombus vertex from v, and the opposite centre is the second farthest. The rhombus vertices themselves can pay only along the long diagonal, since A and B each see the other three at one distance and each tip sees both centres at one distance.
- *Vertices on the same side are closer.* If v and w are on the same side of the short diagonal, and w is no farther out than v in the direction of the long diagonal, then w is closer to v than the opposite tip is.

**The reduction.** Let v~R~ be the vertex of the polygon farthest out in the direction of T~2~. By the three facts, every vertex on its own side, and every other rhombus vertex, is closer to v~R~ than T~1~ is. So v~R~ seeing T~1~ is a payment, unless some vertex on the far side sits at exactly the same distance from v~R~ as T~1~ does. Call that a *cross rescue*. The same holds at the other end with T~2~ as the target, and the two payments are different. Hence fewer than two payments forces a cross rescue at one end or at both.

**Where it stops.** Cross rescues exist. A rhombus and four further points can be in convex position with both ends rescued at once (found numerically; this shows only the rescue, not a counterexample). What remains is to show that rescues at both ends cannot coexist with all the other equalities that "at most one payment" demands. A count suggests they cannot, since each outside vertex costs at least three equations and brings two degrees of freedom. But the refuting octagons exist against a similar count, so this is a heuristic and not a proof. The n = 10 near misses fit the reduction: one end pays and the other is rescued across.

*Checks.* The two distance identities are exact. The same-side inequality was confirmed on 8 × 10⁷ random pairs by a reviewer and on 1.5 million more by us; the ratio of the two distances never exceeded 0.997.

## 4. Good pairs across caps

*Background.* The published bounds count pairs of vertices inside one cap of the smallest enclosing circle. A pair with its endpoints in two different caps is *bad* if two vertices are equidistant from its endpoints, and *good* otherwise. A positive proportion of good cross-cap pairs would improve the record. Section 6.1 of the report has the counts for n = 9, 12 and 15; this section records what forces them.

**Three ingredients, all needed.** The search uses only the order of the distances and, for each angle, whether it is at least or at most 60°.

- *The 60° family.* The longest side of a triangle faces an angle of at least 60°, larger sides face larger angles, and a convex corner cannot contain three disjoint angles of 60° or more.
- *The quadrilateral inequality.* In a convex quadrilateral the two diagonals together are longer than either pair of opposite sides.
- *The cap fact.* For three vertices i, j, l in this order inside one cap, il is the longest side of the triangle, because the angle at j exceeds 90° when the cap spans less than a half circle.

With the 60° family alone, 16 of the 18 cross-cap pairs at n = 9 can be bad. With all three ingredients exactly 11 can, and exactly 23 of 36 at n = 12. This agrees with our main encoding, which was written separately. Dropping any one of the three allows a twelfth bad pair at n = 9. Two further facts (a chord has at most one apex on each side; two circles share at most two vertices) are not needed for these counts. The cap fact is needed only in a weak form: distances from the end of a cap increase along the cap.

**The forbidden sets are not local.** At n = 9 there are exactly 10,093 minimal sets of cross-cap pairs that cannot all be bad, with 6 to 11 pairs each. Together they force 7 good pairs. But the argument "every forbidden set contains a good pair, now average" can certify at most 8/3 good pairs from them. As n grows the forbidden sets come in two kinds. Some are tied to the six vertices next to the contact points, and these can only ever give a bounded number of good pairs. The others involve vertices in the middle of the caps, and they are large. At n = 18 the 27 middle pairs cannot all be bad, and no smaller set of them is forbidden. At n = 21 the smallest forbidden set has 35 of the 48 middle pairs, although for any choice of three middle vertices in each cap all the pairs among the chosen vertices can be bad.

**Consequence.** With these facts there is no proof of the form "a small forbidden configuration, then averaging". Either the forced number of good pairs is not quadratic at all, or a proof has to count configurations together with their apexes. The data (7 and 13 good pairs, and an unfinished 19 at n = 15) fit a straight line as well as a fixed proportion, so they do not decide between the two. Even "not all 18 pairs are bad" at n = 9 has no hand proof so far: the smallest solver certificate has 584 clauses.

## Provenance and checks

The four arguments were first written up as working notes on 24 November 2026 in a second Claude workspace. This note condenses them and adds the checks made afterwards on the main machine. The checks called separate or independent above were run from different code: the divisibility computation of Section 1, the rhombus identities and inequality of Section 3, and the cross-cap counts of Section 4. The limits stated in Section 11 of the report apply here as well.

## References

- P. Erdős, P. Fishburn, Multiplicities of interpoint distances in finite planar sets, Discrete Appl. Math. 60 (1995) 141-147.
- J. Solymosi, J. Zahl, Improved Elekes-Szabó type estimates using proximity, J. Combin. Theory Ser. A 201 (2024); arXiv 2211.13294.
- O. E. Raz, M. Sharir, F. de Zeeuw, Polynomials vanishing on Cartesian products: the Elekes-Szabó theorem revisited, Duke Math. J. 165 (2016).
- P. J. Lee, Erdős Problem #982: partial results, computational evidence, dead ends and the open step, status report, 3 December 2026 (in this repository).
