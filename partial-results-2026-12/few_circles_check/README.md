# Few circles: the exact computation behind "no additive structure"

Section 1 of the supplementary note (`../report/Erdos982_supplementary_note_2026-12-03.pdf`) proves that n points on few
concentric circles contain a point with n/2 - o(n) distinct distances, conditional on a theorem of Solymosi and Zahl.
The one step that is a computation is Step 4: the cubic

    G(u, v, w) = u^2 (q v - p w) + (p^2 - q^2) u v w + v w (q w - p v)

has no additive structure. If it had, G would divide the numerator N of D_w D_v log(G_v / G_w), where D_v and D_w
are the derivatives along the surface G = 0. The scripts compute the pseudo-remainder of N by G in u.

| Script | What it does | Run time |
|---|---|---|
| `chk51.py` | The test on four surfaces known to be additive (remainder 0), one generic surface (remainder not 0), and the cubic at three pairs of radii. Also checks irreducibility and the factorisation at p = q. | a few seconds |
| `chk51_sym.py` | The same remainder with p and q as symbols. Prints its factorisation. | about 2.5 minutes |

Expected output of `chk51_sym.py`: the remainder is not the zero polynomial; it factors as
-2 p^2 q^2 v^3 w^3 (p - q)(p + q)(p w - q v)^2 times a polynomial with 400 terms, and that polynomial has the
coefficients p^3 q^6 (on v^13) and p^6 q^3 (on w^13). So the remainder is non-zero for all positive p != q.

Both scripts were written separately from the code used in the original working note and agree with it.
Requires Python 3 with sympy.
