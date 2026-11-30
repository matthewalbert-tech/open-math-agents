# RESULT.md (sweep)

**No open case is proved.** What I did get: an exact map of what the "sweep" mechanisms can reach, a concrete
fourfold they all miss with a reason for each miss, and a reduction of that fourfold to one deformation statement.
The two lemmas and the density statement may be new as stated. Their ingredients are classical.

## What is new (as far as I can tell)
1. **Sweeps, precisely.** (Lemma 1) A cylinder map from a family of r-dimensional subvarieties hits H^4 only from
   H^{2e+2r−4}(B). So families of surfaces give nothing beyond their members. Families of curves are the only
   cylinders Lefschetz (1,1) can feed, and "some curve family works" is equivalent to HC. (Theorem S, argued)
   For X fibred in surfaces over a surface, HC(X) ⇔ the Hodge classes of IH²(B, 𝕋) are algebraic, where 𝕋 is the
   transcendental part of the fibres' H². The mechanism closes on its own iff Hdg(IH²(B,𝕋)) = 0.
2. **OC22 located.** (Prop. 2, proved) Let R(X) = V(X) ∩ (N¹)^⊥, with V = the largest sub-Hodge structure of
   H⁴_prim with no (4,0) part. Then OC22 ⇔ R(X) has no Hodge class, and GHC (coniveau 1) ⇔ R(X) = 0. So
   GHC₁ ⇒ OC22 ⇒ HC.
3. **A {2,3} barrier at Picard rank 16.** For a K3 S with End(T) = Q, the algebraic Hodge similitudes out of T(S)
   form a group G(S) ⊂ Q_{>0}/squares, and HC for all S × S' ⇔ every prime lies in G(S). Two lemmas:
   - Lemma A (proved, using Nikulin's ranks): at ρ = 16, symplectic quotient maps give only factors 2^a·3^b.
   - Lemma C (argued, count checked by script): elliptic K3s with a rational p-isogeny, p ≥ 5, come in families
     of dimension ≤ 2, so ρ ≥ 18. The same count gives the known values ρ ≥ 10 for p = 2 and ρ ≥ 14 for p = 3.
4. **Explicit instance outside every cited mechanism.** Take L = U ⊕ ⟨2⟩ ⊕ ⟨−4⟩ ⊕ ⟨−6⟩ ⊕ ⟨−6⟩, which has rational
   Witt index 1 (checked by script). Let S be very general with T(S) = L, and S' the K3 with T(S') = L(7) and the
   same period. Then X = S × S' has exactly one exceptional Hodge class φ, a similitude of factor 7, and each
   known mechanism misses it:
   - Mukai/Buskin: φ is not a multiple of an isometry.
   - Kummer: rank T = 6.
   - Lemmas A and C: 7 ∉ ⟨2,3⟩.
   - Kuga–Satake: Morrison needs ρ ≥ 17; the Paranjape, Varesco and Floccari families all have Witt index ≥ 2.
5. **Density (Prop. V, proved modulo two standard citations).** The Hodge locus of φ is the whole 4-dimensional
   period domain D_L. φ is algebraic on a dense subset of it: the ρ = 19 points, via Shioda–Inose and HC for
   products of elliptic curves. So HC for item 4 follows from the Variational Hodge Conjecture for this one
   family. It also shows that real-multiplication classes are specialisations of similitude classes, not the
   other way round.

## Sharpest open sub-question (an OC22 instance)
For very general σ ∈ D_L, is the class φ_σ ∈ H⁴(S_σ × S'_σ) algebraic? Equivalently:
- 7 ∈ G(S_σ);
- OC22 holds for X_σ (proved equivalent in NOTEBOOK §5);
- the flat class φ, already algebraic on the dense ρ = 19 locus, is algebraic at the generic point.

The concrete form is this. Find, at one ρ = 19 point, a single sheaf on S × S' whose ch₂ is φ modulo flat
algebraic classes, with an injective Buchweitz–Flenner semiregularity map into H³(X, Ω¹) (dimension 40). That
does for similitudes what Buskin does for isometries and Markman for Weil classes. The cycle that exists
pointwise is a sum of pieces, none of which is flat, so it cannot be deformed as it is.

## Confidence
- High: Lemma 1, Prop. 2, the G(S) formalism, Lemma A (given Nikulin), Prop. V(a).
- Medium: Prop. V(b) (cites Morrison's ρ ≥ 19 Shioda–Inose structure and HC for products of elliptic curves, both
  from memory); Lemma C (the cost table was not checked against a reference); Theorem S (decomposition-theorem
  gaps G1/G2, as in RUNG 2.8).
- Weakest: the claim that item 4 is outside *all* known results. It rests on my reading of Floccari's Thm 1.3
  through a summary, and on a limited search. There could be a ρ = 16 KS result I did not find.
