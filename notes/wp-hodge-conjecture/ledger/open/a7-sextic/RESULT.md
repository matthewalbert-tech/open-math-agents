# A7 result (a7-sextic)

**Nothing new on the Hodge conjecture. The two-plane question closes: no gap.** Reproducible script, two primes,
cross-checked on four known cases plus a deliberate break.

Numbers (Zariski tangent codimension of the Hodge locus of alpha = a1[P1] + a2[P2] at the Fermat sextic fourfold,
vs codimension of the algebraic locus):
- planes meet in a point: 38 vs 38 (sextics containing both planes). Equal. Already Movasati, arXiv 1602.06607 =
  Ch. 18 of his 2021 book, Thm 1 and table entry (4,6,0 | 38,38).
- disjoint planes: 38 vs 38. Equal (same source).
- planes meet in a line: 32. Bigger than "contains both planes" (35), but equal to "contains a quadric surface" (32):
  P1 u P2 is a degenerate quadric, so the class stays algebraic. Closes.
- checks: K3 line 1, cubic fourfold plane 1, quartic fourfold plane 6, sextic plane 19; random functional 426 (max).

Sharpest open sub-question isolated (d = 6 is special): a Duque-Villaflor *fake linear cycle* lambda on the Fermat
sextic fourfold (ANT 17 (2023)). Script reproduces tangent codim 19 and adds: lambda is a combination of the six planes
cut out by the P^3 {x2 = z x3, x4 = z x5}; no coarser grouping of those planes carries lambda; the locus where that
P^3-section stays six planes is smooth of codim 57 and carries lambda. So the reduced Hodge locus of lambda has codim
between 20 and 57, and is not known. If it is below 57 (and not explained by other cycles), its generic member carries
a Hodge class not known to be algebraic. Deciding this needs higher-order period expansions; recipe in NOTEBOOK.md 5.

Caveats: ranks are over F_p (lower bounds for char 0; two primes agree). The tangent test is blind to whether the
class is rational (break with a non-rational c survived), so rationality comes from Duque-Villaflor, not the script.
Confidence: high on the numbers and the two-plane conclusion; medium on the 20..57 bracket (lower end uses D-V Thm 1.2).
