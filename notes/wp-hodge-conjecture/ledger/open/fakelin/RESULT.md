# fakelin RESULT (ledger leaf FL: Duque-Villaflor fake linear cycle on the Fermat sextic fourfold)

**New (as far as the literature check found): the branch of the Hodge locus through V57 is V57 itself. The
reduced Hodge locus component containing V57 has codimension exactly 57, and the Hodge locus is smooth (reduced)
there at its generic point. On that branch the fake class is a combination of six planes in a P^3 section, so it
is algebraic. This branch of FL is a dead leaf.** Not settled: other components through the Fermat point that do
not contain V57.

How: an explicit Taylor expansion of the periods around Fermat (Griffiths pole reduction, closed form
Phi_m(x^g) = prod ((r_i+1)/6)_{q_i} / ((m-1)!/2) * c(r)). The Jacobian of the Hodge-locus equations was expanded along
an explicit curve inside V57 (six planes in a fixed P^3 moving into general position), and its rank over F_p((eps))
was read off from block-Toeplitz ranks. Counts of elementary divisors with valuation < N, N = 1..6:
19, 47, 49, 49, 57, 57 (p = 1000000009). Order 5 was repeated on two more curves: 19, 47, 49, 49, 57 at
p = 754974721 and on a denser curve at p = 1000000009. 57 is also the a-priori maximum, so the tangent codim at the
generic curve point is exactly 57 in characteristic 0 (a nonzero minor mod p lifts). Order 2 at Fermat alone only
gives [47, 57]: the rank is 28 where 38 would be needed.

Checks: the order-2 obstruction is 0 for one plane and for two planes meeting in a point or disjoint. Two planes
meeting in a line reproduce Duque-Villaflor arXiv 2312.17222 Thm 5.1 (zero iff r = r'). Along curves, every
generator vanishes to eps^6 for the fake class and to eps^4 for planes; a plane off the curve does not vanish. The
curve test gives 35 = codim(V_P cap V_P') for rP + r'P' with r != r' (consistent with Kloosterman 2025). Deliberate
breaks: drop the Pochhammer weights, or replace C(k+j-1, j) by 1. Each break makes these checks FAIL (rank 147
instead of 0; 46 nonzero generators at eps^2; a count of 64, above the bound of 57).

Sharpest open sub-question: does HL_lambda have a component through the Fermat point that does not contain V57?
Such a component would have codim >= 20, with its tangent cone inside the order-2 cone V(q) (about 444 quadrics on
the 443-dim tangent space). Deciding this needs the global dimension of V(q) (plus higher-order cones), which is out
of pure-Python reach here. Side correction to a7: for two planes meeting in a line, the "quadric surface" explanation
holds only when a1 = a2. When a1 != a2 the locus is singular at Fermat and equals V_P1 cap V_P2 (codim 35)
generically, so the class is still algebraic.

Confidence: high on the numbers (2 primes, 3 curves). Medium-high on the conclusion: it rests on the period formula,
which passed every check and every literature reproduction, and on the Villaflor/D-V functional normalisation.
Literature: 2 searches plus 3 page reads. The reduced codim was not found published, but a recent paper could have
been missed.
