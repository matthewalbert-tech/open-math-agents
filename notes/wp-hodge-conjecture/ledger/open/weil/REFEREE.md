# REFEREE (weil), referee-weil, 2026-11-29

Scope: RESULT.md, NOTEBOOK.md, invariants.py. Paper and literature only. Sources were read this session
through arXiv abstract and HTML pages, summarised by a fetch model. Where a fact rests on that summary
rather than the exact wording, it is flagged.

## Headline (GAPs first; nothing WRONG in the mathematics)

- **GAP: the "Consequence" of Lemma B is overstated.** RESULT says "a semi-regular object has to mix the
  two factors". Lemma B excludes only a *single* box product F ⊠ G. Direct sums of box products, and
  sheaves built from them, do realise the Hodge condition at the product point:
  - Choose rational K-classes x_i on A4 and y_i on S2 with ch(x_i) = a_i and ch(y_i) = b_i, where
    a_i ∈ HW(A4) and b_i ∈ HW(S2) are algebraic. ch is an isomorphism K_0 ⊗ Q → CH* ⊗ Q.
  - Then Σ x_i ⊠ y_i has ch = Σ a_i ⊗ b_i. This can be any element of HW(A6) ⊂ HW(A4) ⊗ HW(S2), with
    nothing in other degrees.
  - Clear denominators and add r·[O(-m)]. The result is the class of an honest coherent sheaf, or of a
    perfect complex ⊕ F_i ⊠ G_i[ε_i]. Its ch lies in Q[θ] + HW with a non-zero HW part.

  So the real obstruction is semi-regularity, not the Hodge condition. For such sums, semi-regularity is
  likely to fail because of the cross terms Ext²(E_i, E_j), but nobody has checked this. The statement
  should be weakened to "not a single box product".
- **GAP (minor, repaired here): the notebook's proof of Lemma B.** Case rk G = 0 tacitly assumes that ch₂(F)
  and c₁(G) lie in the generic Hodge spaces (θ-part + HW-part). At special points of the product locus
  they need not. A convention-free proof that covers every point:
  - The (4,2) Künneth piece of ch₃(F ⊠ G) is f₄ ⊗ g₂, a tensor of rank ≤ 1 in H⁴(A4) ⊗ H²(S2).
  - The target there is 3λ θ₄² ⊗ θ₂ + w with w ∈ HW(A6) non-zero.
  - HW(A6) = HW(A4) ⊗_K HW(S2) is one factor of K ⊗_Q K ≅ K × K. A non-zero pure tensor x ⊗ y has both
    components non-zero, so w has tensor rank exactly 2.
  - θ₄² is independent of HW(A4), and θ₂ is independent of HW(S2). So the target has rank ≥ 2 > 1.
    Contradiction.

  With this proof, Lemma B is CORRECT, and the first-order check is not needed for it.
- **GAP (wording): "the smallest open case".** The arithmetic is right (item 2), but "the" general
  non-split Weil sixfold is only *a* minimal-dimension open family. The notebook itself leaves open
  whether sixfolds carry other exceptional classes, for example CM sixfolds, and those cases are not shown
  to be known. Suggested wording: "an open case in dimension 6, the least dimension where open cases can
  occur (given Cor. 1.3)".

## 1. Frontier: CORRECT

- Markman arXiv 2502.03415 (v1 5 Feb 2025, v2 8 Jun 2025, 96 pp.). From the abstract:
  - Weil classes are algebraic on abelian sixfolds of Weil type of **discriminant −1**, for all imaginary
    quadratic K.
  - Via Schoen's degeneration argument, they are algebraic on all Weil fourfolds (all discriminants).
  - Hence HC holds for abelian fourfolds. The sixfold statement is Thm 1.5.1 (HTML).
- Markman ICM survey arXiv 2509.23403 (v2 11 Feb 2026). Read from the HTML:
  - Thm 1.2: Weil classes are algebraic on Weil fourfolds and on sixfolds "of split Weil type".
  - Cor. 1.3: "The Hodge conjecture holds for abelian varieties of dimension ≤5."
  - The abstract says the same.
- **Meaning of split.** Survey: H "has an isotropic subspace of half the dimension". The discriminant is
  det H in Q*/Nm(K*), with no sign normalisation (2502.03415 §1.1).
  - Brosnan, arXiv 2609.14169, Prop. 4: an n-dimensional isotropic subspace exists ⇔ disc H = (−1)^n with
    signature (n,n).
  - So for sixfolds, split ⇔ det H ≡ −1. This matches Markman's "discriminant −1".
- **Convention warning (UNSURE, does not affect the result).**
  - Koike (math/0211304, abstract) calls his Q(i) sixfolds "discriminant 1". Markman §1.1 cites the same
    work [K] as "discriminant −1". So Koike normalises differently, as the notebook's sign check guessed.
  - Markman §1.1 also cites Schoen [S1] for Q(i) fourfolds as "discriminant −1". A signature-(2,2) form has
    det > 0, so this cannot be literal det H. It is a cross-convention citation or a slip.
  - Anyone quoting discriminant values from older papers must re-normalise. The intrinsic test ("is there a
    half-dimensional isotropic subspace?") avoids the issue.

## 2. Non-split instance: CORRECT (wording GAP above)

Take K = Q(i) and H = diag(1,1,1,−1,−1,−3), which has signature (3,3).
- Witt decomposition: two hyperbolic planes, from the pairs (1,−1), plus diag(1,−3).
- diag(1,−3) is isotropic iff x x̄ = 3 y ȳ has a solution with y ≠ 0, i.e. iff 3 ∈ Nm(Q(i)*). 3 is not
  a norm: it is not a sum of two rational squares, since v₃ = 1 and 3 ≡ 3 mod 4.
- So the Witt index is 2 < 3, and the form is non-split.
- Equivalently, by Landherr, det = −3 ≢ −1 mod sums of two squares. Both conventions above give the same
  answer.
- Further facts:
  - The moduli count is 9 = dim U(3,3)/U(3)×U(3).
  - Hg = SU(H) for a very general member is standard (van Geemen).
  - 2502.03415 and the survey cover only discriminant −1 / split sixfolds, so this family is not covered
    there.
  - Brosnan (2609.14169) adds a relevant fact the notebook missed: maximal unipotent degenerations occur
    only when disc = (−1)^n. Non-split components have none, so Schoen/Kontsevich-type degeneration
    arguments cannot start there.

## 3. Lemma B: CORRECT (with the repaired proof above); stated Consequence is a GAP

- The first-order computation is right:
  - A K-equivariant v: W^{1,0} → W^{0,1} is nilpotent on W, so it acts on ∧⁶W by trace 0 and HW stays Hodge.
  - The normal direction a₁ ↦ b₃ moves ω ⊗ 1 off type (2,2).
- That computation only supports case rk G ≠ 0. Lemma B is a pointwise statement at the product point and
  needs no first-order argument.

## 4. Lemma P: CORRECT (folklore-level; not found verbatim)

Write δ := −det H. Signature (3,3) gives δ > 0.
- **Split criterion.** Split ⇔ det H ≡ −1 ⇔ δ ∈ Nm(K*). By the Hasse norm theorem (K/Q is cyclic), this
  holds iff δ is a local norm at every place:
  - Infinity: δ > 0, so it is a norm.
  - Split primes: every element is a norm.
  - Inert p: the extension is unramified, so the norm group is Z_p*·p^{2Z}. Hence δ is a local norm iff
    v_p(δ) is even. This is true for p = 2 as well (spot check: x² + xy + y² represents 1, 3, 5, 7 mod 8).
  - The single ramified place: the product formula for Hilbert symbols forces it.
- **Linking v_p(det H) to the polarization type, at inert p:**
  - Λ_p is free over the DVR O_{K,p}.
  - Λ^{#E} = Λ^{#H}, because the inverse different is O_{K,p} (unramified) and c ∈ Q*·√−d is a p-unit
    (p ∤ d; for 2 inert, d ≡ 3 mod 8).
  - The O-length of Λ^#/Λ is v_p(det H_Λ), and the Z_p-length is twice that (residue degree 2). The
    Z_p-length is also v_p(disc E) = 2·v_p(d₁⋯d₆).
  - Changing to a global K-basis changes det H by a local norm, i.e. by an even valuation. Rescaling c by
    a rational changes it by r⁶.
- So the parity statement holds, and "principally polarized ⇒ split" follows.
- The restriction of the "2-power types are split" remark to Q(i) and Q(√−2), where 2 ramifies, is
  correct. For Q(√−p) with p ≡ 3 mod 8, 2 is inert, and the remark would fail.
- The example's type "(1,1,1,1,1,3)" is right at 3. Powers of 2 may differ depending on c and Λ, which is
  harmless.

## 5. invariants.py: CORRECT, and the break test is real

- **Ran it (6 s):**
  - SL2: 1,0,3,0,1.
  - SL4: 1,0,1,0,3,0,1,0,1.
  - SL6: 1,0,1,0,1,0,3,0,1,0,1,0,1.
  - Product point A4 × S2, H⁶ = 1 + 9 + 1 = 11.
- **Exactness:** the per-variable exponents of the integrand are ≤ (m−1) + 2 = 7 < N = 8, so
  root-of-unity averaging is exact.
- **Independent check:** inv(∧^aV ⊗ ∧^bV*) = 1 iff a = b or (a,b) ∈ {(m,0), (0,m)}. This gives the same
  table and the same 11.
- **Break 1 (U(6), det⁰ only):** H⁶ drops 3 → 1. SL4 H⁴ drops 3 → 1, SL2 H² drops 3 → 1, and the product
  drops 11 → 3. Claim confirmed.
- **Break 2 (N = 3, aliasing):** the output is garbage. The script is not a constant.
- **Modelling caveat:** for the "11" to be the Hodge count at a very general product point, one needs
  Hg = SU(H₄) × SU(H₂). This holds by Goursat, since the factors are simple and non-isogenous. The S2 factor
  is a QM surface (Picard number 3), consistent with I2[2] = 3.

## 6. Novelty

- **Lemma B:** not found in van Geemen, Schoen, Moonen–Zarhin, Markman or Floccari. It is an elementary
  tensor-rank remark. Markman's survey §8 uses box products F₁ ⊠ F₂ as building blocks, which is
  consistent with the point that single products are insufficient. Value: low.
- **Lemma P:** not found verbatim. It is a standard local computation (Landherr + Hasse + comparing
  elementary divisors).
  - Nearest literature: Brosnan, arXiv 2609.14169 (disc = (−1)^n ⇔ split ⇔ maximal degenerations).
  - Also van Geemen, arXiv 2205.00483: the fourfolds constructed via Markman/O'Grady always have trivial
    discriminant.
  - Lemma P explains such observations, but should be labelled "standard, presumably known".
- **Idea 1** (product lift to split 8-folds) is Schoen's product trick, as the notebook says.

## Verdicts

| item | verdict |
|---|---|
| 1 Frontier (2502.03415, 2509.23403 Cor 1.3; split = half-dim isotropic = det H ≡ (−1)^n) | CORRECT (older papers' disc conventions differ: UNSURE note) |
| 2 Non-split instance Q(i), diag(1,1,1,−1,−1,−3) | CORRECT; "the smallest open case" wording GAP |
| 3 Lemma B | CORRECT with the repaired rank proof; RESULT's "must mix the factors" consequence GAP (direct sums / complexes of box products not excluded) |
| 4 Lemma P (incl. inert 2) | CORRECT; CORRECT BUT presumably KNOWN (standard local argument; cf. Brosnan 2609.14169) |
| 5 invariants.py + break test | CORRECT (independently recomputed; both breaks fail as expected) |
| 6 Novelty | B: not found, elementary; P: not found verbatim, folklore-level; missed citation Brosnan 2609.14169 |
