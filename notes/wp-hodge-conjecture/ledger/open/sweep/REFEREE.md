# REFEREE.md (sweep), by referee-sweep, 2026-11-29

Paper and literature only. I re-ran `forms.py` and `gamma0_dims.py` and wrote one extra Hilbert-symbol check (scratch,
not kept). I fetched the arXiv abstracts or HTML of 2210.02948, 2607.07528, 2304.02519, 2203.09778, 2501.02315,
2504.13607 and 1510.07465, plus a search hit for van Geemen–Schütt 2310.05196. Theorem numbers marked
"(html via summary)" were read through a fetch summary, not line by line.
`open/a3-similitude/REFEREE.md` does not exist yet, so the consistency check is against a3's RESULT.md only.

## Headline
- **WRONG (one claim, not load-bearing):** Lemma C's conclusion "p ≥ 5 ⇒ ρ ≥ 18". The counterexample is
  van Geemen–Schütt (arXiv 2310.05196, Forum Math. Sigma 2025): an elliptic K3 with a fibrewise 7-isogeny and
  ρ = 16 (RM by Q(√7), a member of a 1-dimensional family). The error is the logic: a d-dimensional family has
  generic ρ ≤ 20 − d, not ≥. The part SIM7 needs survives: these K3s lie in a countable union of families of
  dimension ≤ 2, which a very general point of the 4-dimensional D_L avoids.
- **GAP:** "G(S) is a subgroup" is not proved. Composition gives c1·c2 ∈ G(S_{c2}), not c1·c2 ∈ G(S). So the
  form "HC for all S × S' ⇔ every prime lies in G(S)" is unproved in the ⇐ direction. This does not affect SIM7,
  because 7 is prime.
- **Recommendation: SIM7 is a genuine open leaf.** Every lattice and Hodge check passes. Every result I could find
  misses it, including three papers the sweep did not cite (Floccari 2501.02315, Floccari–Fu 2504.13607,
  van Geemen–Schütt 2310.05196). One residual risk before filing: Markman's later Hodge–Weil result for arbitrary
  discriminant, cited in Floccari–Fu 2504.13607v2. It gives HC for powers of KS(S). It does not by itself give the
  Kuga–Satake correspondence for S. Check the papers citing it for a rank-6 KS-HC result before calling SIM7 open
  in anything filed.

## 1. Lemma 1 and Prop 2
- **Lemma 1: CORRECT** (standard degree bookkeeping). Γ has codimension 4 − r in B × X, so Γ_* raises degree by
  2(4 − r) − 2e, which forces k = 2e + 2r − 4. The r = 1 ⇔ HC remark is trivially true: take e = 1 and sweep each
  surface of a cycle by a pencil. Folklore, not new.
- **Prop 2: CORRECT BUT KNOWN in substance.**
  - (a) is the standard argument: α^⊥ is a sub-HS containing H^{4,0}, and Hodge–Riemann non-degeneracy holds on
    sub-HS. One unstated step is fine: V^{4,0} ⊂ T ∩ T^⊥ = 0.
  - (b) is a tautology once N¹ = h·H² + N¹_prim, which is checked.
  - (c) and the chain GHC₁ ⇒ OC22 ⇒ HC are the classical facts below. The notation R(X) and the exact phrase
    "OC22 ⇔ Hdg(R) = 0" are the team's own packaging.
    - Hodge classes supported on a divisor are algebraic: Lefschetz (1,1) on a resolution, plus semisimplicity.
      See Voisin, *Lectures on the Hodge and Grothendieck–Hodge conjectures* (Rend. Sem. Mat. Torino 2011).
    - GHC at coniveau 1 implies HC for H⁴ of a fourfold. The source is Grothendieck 1969 ("Hodge's general
      conjecture is false for trivial reasons").
    - Citation level: memory, standard.
- Theorem S was not asked about. It stays ARGUED, with gaps G1/G2 as stated. Its sanity check is correct.

## 2. The G(S) framing: partly GAP
- **CORRECT:**
  - For End(T) = Q, any non-zero Hodge map T(S) → T(S') is an isomorphism.
  - Hodge-invariant symmetric forms on T correspond to self-adjoint Hodge endomorphisms, so the form is c·q.
  - Hom_HS = Q·φ, and λφ is an isometry ⇔ λ²c = 1.
  - By Buskin/Huybrechts, the choice of the factor-c partner does not matter.
  - G(S) depends only on the rational Hodge isometry class of S.
  - "HC for all S × S' with Hom ≠ 0 ⇔ G(S) = Q_{>0}/□" holds by definition.
  - The partner-existence claim (rank ≤ 10, Nikulin 1.12.3, surjectivity of the period map) is correct.
- **GAP:** closure under products. Given algebraic φ_i: S → S_i of factor c_i, the composite φ1∘φ2^t goes
  S_2 → S_1 and has factor c1c2 relative to S_2. What is provable is G(S_c) = c·G(S) for c ∈ G(S). Closure
  c1, c2 ∈ G(S) ⇒ c1c2 ∈ G(S) is equivalent to c2 ∈ G(S_{c1}), which is not shown. Without closure, "every prime
  lies in G(S)" does not give every c.
  - Fix A: quantify over the whole similarity class: HC for all S × S' ⇔ every prime lies in G(S°) for every K3 S°
    Hodge-similar to S.
  - Fix B: call G(S) a subset containing 1, closed under c ↦ c⁻¹ (trivial mod squares).
- Lemma A's statement "every composite has factor in ⟨2,3⟩" is unaffected: it bounds the reachable set from above.

## 3. Lemma A and Lemma C
- **Lemma A: CORRECT BUT KNOWN.**
  - Nikulin 1979 gives coinvariant ranks 8, 12, 16, 18 for Z/2, Z/3, Z/5, Z/7, and none for p ≥ 11. A G-invariant
    ample class gives ρ ≥ rank + 1.
  - The factor-|G| computation is right: q_Y(π_*x, π_*y) = |G|·q_S(x, y).
  - Prime-degree isogenies from symplectic Z/p are already classified in Boissière–Sarti–Veniani, "On prime degree
    isogenies between K3 surfaces", Rend. Circ. Mat. Palermo 66 (2017), arXiv 1510.07465 (abstract read).
    Hashimoto's 2012 classification gives minimal rank 16 for any group containing an element of order 5.
  - The ρ = 16 corollary (|G| = 2^a·3^b) is immediate from these.
- **Lemma C: the dimension count is CORRECT (ARGUED); the ρ claim is WRONG.**
  - Re-run of `gamma0_dims.py`: p = 2: ≤ 10; p = 3: ≤ 6; p = 5: ≤ 2; p = 7: ≤ 2; p = 13: ≤ 0. Same as the notebook.
  - Hand check of p = 7, k = 1: cusps 8 + two order-3 points × 2 = 12, so two twists, dimension 2.
  - The cost table (III/III* when j − 1728 vanishes to odd order; II/IV, IV/II* by order mod 3; +6 per star) is
    right.
  - X_0(p) has genus 0 exactly for p = 2, 3, 5, 7, 13, so there are none for p = 11 or p ≥ 17. CORRECT.
  - Error: "dimension ≤ 2 ⇒ generic ρ ≥ 18" reverses the inequality. Torelli gives d ≤ 20 − ρ_gen. The p = 2 and
    p = 3 "matches" hold only because those families happen to be lattice-determined (van Geemen–Sarti 2007; the
    Garbagnati–Sarti torsion-section values).
  - Counterexample (search summary of arXiv 2310.05196): van Geemen–Schütt give an elliptic K3 with ρ = 16 and a
    fibrewise 7-isogeny. Composed with t ↦ 49/t, it gives a degree-7 self-map acting by √7, so End ≠ Q. The same
    paper has a 5-isogeny example with ρ = 18.
  - Fix: delete "ρ ≥ 18" from Lemma C and RESULT item 3. Keep "countably many families of dimension ≤ 2".
  - Add one line on genus-one fibrations without a section: pass to the Jacobian, which has the same rational T and
    the same period. With that line, the SIM7 consequence holds as written.
- Overlap to know about, not a source of record: an AI-written, unrefereed preprint on rstation.ai ("Claude
  (Anthropic), operated by J. Ospina", 3 Nov 2026) states the same kind of bound (ℓ ∈ {2,3,5,7,13}; only ⟨2,3⟩
  below ρ = 16) and leaves ρ ≥ 16 open. It does not cover SIM7.

## 4. SIM7: L = U ⊕ ⟨2⟩ ⊕ ⟨−4⟩ ⊕ ⟨−6⟩ ⊕ ⟨−6⟩, S' with T(S') = L(7)
- **Lattice: CORRECT.**
  - L is even, rank 6, signature (2,4), det 288.
  - Discriminant group: 2-length 4, 3-length 2.
- **Witt index exactly 1: CORRECT, by hand and by script.**
  - Q4 = ⟨2,−4,−6,−6⟩, d(Q4) = −288 ≡ −2.
  - At 3: −2 ≡ 1 is a square. Hasse c_3 = (2,−6)(2,−6)(−4,−6)(−4,−6)(−6,−6) = (−1)^5 = −1 ≠ (−1,−1)_3 = 1, so
    Q4 is anisotropic. Direct check: over Q_3, Q4 ≅ (x² + y²) − 3(z² + w²), with x² + y² the unramified norm form.
  - At 2: d is not a square, so Q4 is isotropic.
  - At 7: d ≡ −1 is not a square, so Q4 is isotropic.
  - At ∞: Q4 is indefinite, so isotropic. Hasse c_∞ = −1, c_2 = +1, c_7 = +1; reciprocity holds.
  - So Q4 is anisotropic over Q, at exactly one place (3), and L_Q has index 1. L(7) is the same, since scaling
    preserves Witt index: 7Q4 is anisotropic only at 3.
- **Embeddings: CORRECT.**
  - L has an explicit primitive embedding in Λ_K3 = U³ ⊕ E8(−1)²: U → U; ⟨2⟩ ∋ e + f in the second U; ⟨−4⟩ ∋ e − 2f
    in the third U; one ⟨−6⟩ in each E8(−1).
  - For L(7): the 7-length of the discriminant group is 6, and rk + ℓ = 12 < 22, so Nikulin 1.12.3 gives a
    primitive embedding. The complement (even, signature (1,15)) comes for free.
  - The period σ stays in D_{L(7)}, since the positive scalar keeps σ·σ̄ > 0. Surjectivity of the period map
    gives S'. For very general σ, T(S') = L(7) and ρ = 16. NS(S') has signature (1,15), so S' is projective.
- **φ is the only exceptional class: CORRECT.** For very general σ the Mumford–Tate group is SO(L_Q), so
  Hdg(T ⊗ T') = Qφ. NS ⊗ T' and T ⊗ NS' contain no Hodge classes.
- **Coverage. Every mechanism below MISSES; I agree with the sweep, with additions:**
  - Mukai / Buskin 2019 / Huybrechts 2019 / Fu–Vial: isometries only, and 7λ² ≠ 1.
  - Kummer / Shioda–Inose (Morrison 1984): rank T(A) ≤ 5, and a sublattice of U³ would need Witt index 3.
  - Morrison ρ ≥ 17 KS: here ρ = 16.
  - Boissière–Sarti–Veniani 2017 symplectic Z/p: needs ρ ≥ 17 for p ≥ 5.
  - a3 Theorem A: multiplier 2 only. At ρ = 16 it gives 2 ∈ G(S°) for every partner S°, so composites give ⟨2⟩
    (⟨2,3⟩ with Z/3 quotients), never 7.
  - Varesco 2304.02519: the abstract confirms the √2/√3 RM families (End ≠ Q). Thm 0.3 is conditional on KS-HC for
    both factors.
  - Varesco 2203.09778: conditional (abstract confirms), with T_Q = U² ⊕ ⟨a⟩ ⊕ ⟨b⟩, Witt index ≥ 2.
  - Floccari 2210.02948, Thm 1.3 / Lemma 4.10 (html via summary): T(S)_Q ↪ Λ_Kum3(2)_Q, with
    Λ_Kum3 = U³ ⊕ ⟨−8⟩. That ambient has rank 7, signature (3,4) and Witt index 3, so any rank-6 subspace has
    Witt index ≥ 2. L is excluded at every scaling, whatever the complement.
  - Floccari 2501.02315 Thm 5.11 and Floccari–Fu 2607.07528 Thm K (html via summary; 2501.02315 was not cited by
    the sweep): criterion T_Q ↪ U³_Q ⊕ ⟨−m⟩_Q. By hk Lemma 3.1 this fails at p = 3 for both L and L(7): −d is a
    square at 3 and c_3 = −1 ≠ (−1,−1)_3. The criterion is scale-invariant, so S' is excluded too.
  - Floccari–Fu 2504.13607 (not cited by the sweep): the singular-OG6 K3 families. Their KS is a disc-1 Weil
    fourfold, which by Lombardo (as quoted there) ⇔ V ≅ U² ⊕ ⟨a,b⟩, Witt index 2.
  - van Geemen–Schütt 2310.05196 (7-isogeny at ρ = 16): End ≠ Q, in a family of dimension ≤ 2.
  - Paranjape and the 15-nodal family: Witt index 2 or special lattices.
- **Residual risk (UNSURE, not a defect in the sweep):**
  - Markman's arbitrary-discriminant Hodge–Weil theorem (paper number not found) settles HC for powers of KS(S),
    since KS(S) ~ B⁴ with B of Weil type and discriminant ≠ 1 here. KS-HC for S is a different class, on S × KS(S).
    I found no paper deducing it for Witt-index-1 rank-6 lattices. The sweep's Idea 3 reads this the same way.
  - Non-Galois rational maps of degree 7·□ between ρ = 16 K3s, and other correspondences, remain unexcluded. The
    sweep says so.

## 5. Prop V: CORRECT
- (a) Def(S × S') = Def S × Def S' (40-dimensional), and the case analysis is right: L^⊥ of signature (1,15) has no
  positive 2-plane, and φ is injective on L. The Hodge locus is D_L. The whole locus stays projective, since
  L^⊥ ⊂ NS.
- (b), first input: Morrison 1984 (Invent. 75), Cor 6.4. ρ ≥ 19 ⇒ Shioda–Inose structure, T(S) ≅ T(A), via the
  rational maps S ⇢ Km A ⇢ A. Correct citation (memory, standard).
- (b), second input: M isotropic ⇔ NS(A)_Q isotropic (since T ⊕ NS ≅ U³_Q) ⇔ A non-simple. So A ~ E × E, with E
  non-CM when ρ(A) = 3; ρ = 20 points are CM and also fine. HC for products of elliptic curves is classical
  (Tate / Murasaki 1969 non-CM, Imai 1976). Correct (memory).
- Density: rational points are dense on the real null cone of an isotropic Q-quadric, and the perturbation argument
  works. Correct.
- (c) is honestly flagged as conditional on VHC. Use the quasi-projective moduli of L^⊥-polarized pairs as the
  algebraic base.
- Idea 5 (RM is a specialisation of a similitude): CORRECT. Likely known in spirit: Varesco 2304.02519 and
  van Geemen–Schütt work in the same deformation picture.

## 6. Consistency with a3
- **Consistent.** a3 Theorem A(a) (ρ ≥ 11 ⇒ multiplier 2 is algebraic) is a special case of what Lemma A allows,
  2 ∈ ⟨2,3⟩. It applies to every partner of SIM7, since all have ρ = 16. a3 Prop B (ρ ≤ 8: no quotient chain)
  uses the same Nikulin bound as Lemma A.
- **Consequence for the sweep's "secondary example"** (L_Q = U² ⊕ ⟨−2,−6⟩, NOTEBOOK §3.4): if a3 Theorem A holds,
  the factor-2 map to the partner is algebraic. That partner is in the Floccari / Thm 5.11 class (`forms.py`: c = 2
  passes). KS-HC then transfers back (Floccari 2501.02315 Remark 3.7 / Varesco). So the secondary example is not
  open. Mark it "KNOWN modulo a3 Thm A".
- The same trick does not reach SIM7: L(2), L(3), L(6) all have Witt index 1.
- The G(S) group gap does not touch a3: a3 proves 2 ∈ G(S°) uniformly for all ρ ≥ 11 partners.

## Edits I recommend to RESULT.md (not made)
1. Item 3, Lemma C: replace "so ρ ≥ 18" with "families of dimension ≤ 2", and cite van Geemen–Schütt 2310.05196 as
   the ρ = 16 example with End ≠ Q.
2. Item 3, G(S): call it a subset (closed under inverses), or quantify over all Hodge-similar partners.
3. Item 4: add Floccari 2501.02315 Thm 5.11, Floccari–Fu 2504.13607, and Boissière–Sarti–Veniani 2017 to the misses.
   Replace "Witt index ≥ 2 by summary" with the rank-7 / Witt-index-3 argument, which does not depend on the exact
   complement.
4. Prop 2: label it "known in substance (Grothendieck 1969; Voisin 2011)".
5. Before filing: check the papers citing Markman's arbitrary-discriminant Hodge–Weil result for any rank-6 KS-HC
   statement.
