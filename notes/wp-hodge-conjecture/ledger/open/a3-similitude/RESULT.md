# A3 RESULT: Hodge similitudes of multiplier 2 between K3 surfaces (ledger F3e)

**Something new-ish, modest.** The open range of F3e is much smaller than the ledger says (rho <= 16). For multiplier
class 2 and End_HS(T) = Q:

**Theorem A (proved here, short; uses Buskin 2019 + Varesco 2304.02519 Thm 2.1 argument / Prop 2.5 + rational Witt
theory).** The class [phi] on S x S' (so D4 for S x S') is algebraic if
- (a) rho(S) >= 11 -- always; or
- (b) rho(S) = 10 and the Hasse invariant s_p(NS_Q) = 1 at every place where -disc(NS) is a p-adic square; or
- (c) rho(S) = 9 and s_p(NS_Q) = 1 at every place.
Mechanism: S is then rationally Hodge isometric to a K3 X with a Nikulin involution; the degree-2 quotient
X -> Y gives an algebraic multiplier-2 similitude, Buskin's isometries do the rest. The criterion is "<-1>^8 splits
off NS(S)_Q", automatic in rank >= 11. It is symmetric in S, S' (proved; and checked on 7,386 random lattices).
Weakest step: Lemma 1's use of van Geemen-Sarti/Morrison ("Nikulin involution iff E8(-2) primitive in NS"), taken
via Varesco, originals not opened. Novelty: (a) is an immediate corollary of Varesco's Prop 2.5 that I did not find
stated (he treats the RM case S = S'); likely known to experts. (b), (c), the symmetry, and the explicit failures
were not found in the literature.

**Proposition B (obstruction, proved).** If rho <= 8, or rho in {9,10} with the criterion failing (e.g.
NS = <2,-2,-2,-4,-4,-4,-4,-6,-10>, fails at p = 5; this is ~92% of random rho = 9 lattices), then NO chain of K3
surfaces linked by rational Hodge isometries (Buskin/Huybrechts, (twisted) Fourier-Mukai, moduli of sheaves) and
finite-group quotient maps (all degree-2 maps included) connects S to S'. Reason: every K3 in the chain has the
same rank of T; a nontrivial symplectic group needs coinvariant rank >= 8 (= 8 only for Z/2), and the Z/2 case is
exactly the failed criterion; isometries have square multiplier.

**Reduction (idea 3).** In the residual range, the flat class is algebraic on the dense locus where rho jumps to
>= 11, so F3e OPEN-BUT-REDUCES-TO GV for one flat class (family of dim 20 - rho). It breaks on the lack of a degree
bound for the cycles at the special points.

**Sharpest open sub-question.** K3 S of Picard number 9 with NS = <2,-2,-2,-4,-4,-4,-4,-6,-10> (very general, End = Q),
S' with T(S')_Q ~= T(S)_Q(2): is the multiplier-2 class on S x S' algebraic? Remaining routes not excluded:
non-Galois rational maps S ⇢ S' of degree in 2.Q*^2; OG10-type intermediaries; Kuga-Satake (= GK for S, S', open
here; Varesco makes KS(S), KS(S') isogenous); GV along the 11-dim family.

**Ledger edits suggested (not made):** F3e: "genuinely open range rho <= 16" -> "rho <= 8, or rho in {9,10} with the
Hasse condition of Theorem A failing"; record Theorem A as team paper result, needs a referee.

Confidence: Theorem A(a) high (each step standard; quadratic-form facts double-checked by hand and script);
(b),(c) high on the algebra, medium on not having missed a literature statement; Prop B high, but it only rules out
a named toolkit.
