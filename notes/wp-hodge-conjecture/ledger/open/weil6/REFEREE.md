# REFEREE (weil6), referee-weil6, 2026-11-29

Scope: RESULT.md, NOTEBOOK.md and clifford.py in weil6, with ../weil/RESULT.md and ../weil/REFEREE.md as context.
Paper and literature only. arXiv pages were read through a fetch model, so the wording is unverified.
Nothing in the mathematics is WRONG. There are three GAPs, all overclaims in the stated consequences. The
three lemmas themselves check out.

## Headline: GAPs first

- **GAP 1, Lemma T's consequence.** The lemma is correct: a·id_E = 0 on the 9-dimensional space
  W^{0,1}⊗W̄^{0,1}. The conclusion "hence E must be twisted, not a vector-bundle complex" does not follow.
  - Every object of D^b(A) on a smooth projective A is a bounded complex of vector bundles. So the
    phrase "not a vector-bundle complex" is false as written.
  - The trace argument only rules out direct summands of non-zero rank.
  - Rank-0 untwisted objects can satisfy a·id_E = 0. For E = i_*F supported on Z, a·id_E is the
    image of (a|_Z)·id_F. So a·id_E = 0 holds whenever those 9 classes restrict to 0 in H²(O_Z).
  - What Lemma T actually proves: "the obstructions of E along the 9 K¹-invariant B-field directions
    vanish". That is a condition on E. It does not prove E has to be a twisted sheaf.
  - Minor: "with θ-terms the condition is vacuous" needs a θ^k term with k ≤ 4. Hard Lefschetz
    H² → H^{2+2k} fails to be injective for k ≥ 5 on a sixfold, and a∪θ^5 lies in H^{5,7} = 0.
  - Also minor: "K-invariant" should read "invariant under the norm-one torus K¹". K* acts on that
    space by the norm character.
- **GAP 2, Lemma S's "no bypass / minimal" claim.** (S4) proves one thing: no construction can need a
  Q-form of the Spin(q)-module S with Λ*V ≅ End_Q S, for any Y, polarization, isogeny or B-field. It
  does not prove that "the only bypass is to cancel B_H with a second Weil factor". A B-linear version
  of Markman's mechanism is not excluded:
  - C(q) ≅ M_32(B_H) = End_{B_H^op}(S_B), with S_B = Λ*_K V of Q-dimension 128.
  - The notebook's own (Q2) is exactly such a route.
  - Suggested wording: "the Q-spin mechanism cannot apply; any extension must work B_H-linearly
    (for example S_B with its B_H^op-action), or cancel [B_H]".
- **GAP 3 (minor), the A4 × S2 dichotomy is incomplete.** Since [B_{H4}]·[B_{H2}] = [D], both factors
  can be non-split. Example in the W6 component, checked in my script:
  - H4 = diag(1,1,−1,−7) gives B = (−1,7), ramified at {2,7}.
  - H2 = diag(1,−21) gives B = (−1,21), ramified at {3,7}, and Q(i) embeds in it.
  - The product algebra is ramified at {2,3}, which is (−1,3).
  - The direct sum has det −147 ≡ −3 and signature (3,3), so Landherr puts it in the component.

  Also, a "split" Weil surface has End^0 ⊇ M_2(Q), so it is isogenous to E × E, not E × E'. None of
  this affects S × S × S.
- **Note, clifford.py's break test is weak but not empty.** Flipping the sign (−1)^n → (−1)^{n+1}
  multiplies B_H by (−d,−1). That algebra is always ramified at ∞, so every one of the 400 mismatches is
  caught at the real place, and the finite-prime part of the claim is never tested by a break.
  - I ran finite-places-only breaks (δ multiplied by 3, 5, 7 or 13). They are caught in 246, 253, 251
    and 303 of 400 cases. Partial detection is expected, because multiplying by p changes the local
    symbols only at some primes.
  - The true formula gave 0 mismatches over seeds 1 to 4 and 7.
  - Independent check that uses no Hasse invariants (n = 1): brute-force rational points on
    x² + dy² = δz² agree with "B_H split" in 330 of 330 cases.

## 1. Lemma S: CORRECT (standard ingredients; "minimal" GAP above)

- **q = Re H ≅ ⊕ h_i·⟨1,d⟩ = ⟨⟨−d⟩⟩ ⊗ ⟨h_1,…,h_{2n}⟩.**
  - Mod I³ this is ⟨⟨−d, δ⟩⟩, with δ = (−1)^n det H.
  - The I³ remainder has signature 0, since sign(det H) = (−1)^n. I³(Q) is torsion-free, so the
    remainder is 0.
  - So q ≅ ⟨⟨−d,δ⟩⟩ ⊥ hyperbolic in W(Q). Then q is hyperbolic ⇔ (−d,δ) splits ⇔ δ ∈ Nm(K*).
- **Hyperbolicity of the trace form ⇔ H hyperbolic.** This is Jacobson's theorem (Scharlau,
  *Quadratic and Hermitian Forms*, Ch. 10, Thm 1.1). The notebook uses it implicitly and should cite it.
- **Clifford algebra.**
  - The form has dimension 4n and trivial discriminant, so C(q) is central simple, and C_0 = A × A
    with the same Brauer class.
  - C(q) ≅ M_{2^{2n−1}}(B_H), which is M_32(B_H) for n = 3. Dimension check: 2^{12} = 32²·4.
  - The script compares s(q)·s(hyp) with the local symbol. The Hasse–Witt correction factors
    (Lam, Ch. V, Prop. 3.20) depend only on dimension and discriminant, so they cancel. The method is sound.
- **The Λ*_K V module.**
  - The operator v ↦ v∧ + ι_{H(·,v)} squares to H(v,v). It is Q-linear but not K-linear in v.
  - Its commutant contains K. The Q-dimension is 2^{2n+1}, so this module is simple when B_H is
    non-split. If B_H is split, the module is the sum of two copies of the spin module.
  - Consequence: no 64-dimensional rational C(q)-module exists when B_H is non-split. CORRECT.
  - I did not check the descent-datum remark (j² = δ).
- **Markman's convention.** Brosnan Prop. 4 and the survey (citing Deligne–Milne) say split ⇔
  disc = (−1)^n in Q*/Nm K*. That is the same as δ ∈ Nm K*, which is the same as B_H being trivial.
  CORRECT.
- **(S3), uniqueness of the invariant symmetric form.**
  - V_C = W ⊕ W̄, and these are non-isomorphic for SL_6, so End_Hg(V) = K.
  - The form E(a·,·) is symmetric ⇔ ā = −a ⇔ a ∈ Q√−d, and E(√−d·,·) ∝ Re H.
  - At a very general point, alternating invariant forms are Q*·E. So a change of polarization rescales
    H by t ∈ Q*, which changes δ by t^{2n}, a square.
  - Isogenies do not change V_Q.
  - CORRECT.
- **Twisted sheaves.** The twisted Chern character with a rational B-field lands in H*(Y,Q), so (S4)
  covers twisted derived categories of varieties. CORRECT.
- **"Splitness enters Markman only through Re H being Q-hyperbolic".** UNSURE at audit level. This is
  a reading of 2502.03415 (eq. 3.1.2, Lemma 3.1.3) that I could not audit line by line. It is
  consistent with the survey: the spin representation over Z, S⁺_Q, and "(−1)^n ⇔ split".
- **QM-surface description.**
  - If K ⊂ D and D is indefinite, K acts on H^{1,0} with signature (1,1), so S is of Weil type.
  - For a 2-dimensional H, SU(H) ≅ SL_1(Q_H), and its local isotropy matches (−d, −det H)_p at every
    place. So End^0 = (−d, −det H), which is B_H with n = 1. Standard (cf. van Geemen's introduction to
    the Hodge conjecture for abelian varieties; Birkenhake–Lange).
  - B_H is multiplicative on orthogonal sums by bilinearity of (−d, ·).
  - S × S × S: det ≡ (−3)³ ≡ −3 mod Nm Q(i)*, and the signature is (3,3). Landherr then puts it in
    the W6 component. CORRECT.
  - The A4 × S2 statement needs the third case from GAP 3.
- **Instance: B_H = (−1,3)_Q, ramified at {2,3}.** CORRECT (script, and by hand at 3: (−1/3) = −1).

## 2. Lemma Σ: CORRECT

- **Is σ of a direct sum the sum of the summands' maps?** Yes, on the diagonal blocks.
  - At(E) is block-diagonal, and σ_E(x) = tr(x∘At(E)^k/k!).
  - For x in an off-diagonal block, x∘At^k stays off-diagonal and has trace 0.
  - So σ_E = ⊕_i σ_{E_i} on ⊕Ext²(E_i,E_i), and σ_E = 0 on Ext²(E_i,E_j) for i ≠ j.
  - This gives a stronger corollary than the notebook states: full Buchweitz–Flenner semi-regularity
    of ⊕E_i forces Ext²(E_i,E_j) = 0 for all i ≠ j, and makes each E_i semi-regular. The referee's
    earlier worry about cross terms was therefore justified for full semi-regularity.
  - Under the weaker Q11.4-type hypothesis, the cross terms are irrelevant: ob_E(v) = ⊕ ob_{E_i}(v)
    is block-diagonal.
- **Does the summand-wise conclusion follow?** Yes.
  1. ch(E) ∈ Q[θ] + HW is SU(H)-invariant, so v⌟ch(E) = 0 for v ∈ g^{−1,1}.
  2. The identity σ_E(At(E)∘v) = (v⌟ch(E))_k up to constants is a formal trace identity
     (Buchweitz–Flenner, Compositio 2003; in the survey's notation, σ_E ∘ ev_E = ⌋ch(E) ∘ HKR).
     So injectivity gives ob_E(v) = 0.
  3. Block-diagonality gives ob_{E_i}(v) = 0.
  4. The same identity for E_i, which needs no injectivity, gives v⌟ch(E_i) = 0.
  5. Since ch(E_i) is real, also v̄⌟ch(E_i) = 0.
  6. The subalgebra generated by g^{±1} is an ideal: by Jacobi, [g^0,[g^+,g^−]] ⊂ [g^+,g^−]. Since
     sl_6 is simple, the ideal is all of sl_6. Annihilators of a vector form a subalgebra, so
     ch(E_i) ∈ (Λ*V)^{SU(H)} = Q[θ] + HW.
- **Box-product corollary.** Each summand F_i ⊠ G_i then has HW part 0 by the repaired Lemma B (its rank
  argument), so the sum has HW part 0. Shifts only change signs. CORRECT.
- The notebook calls step 2 its weakest point. It is fine for perfect complexes: the obstruction class
  At(E)∘κ for complexes is in Lieblich and Huybrechts–Thomas, and the trace identity is formal.
- Scope caveat, which the notebook states itself: this says nothing about indecomposable objects, cones
  with non-zero differential, or non-split extensions.

## 3. Lemma T: CORRECT as a lemma (consequence GAP 1)

- For a ∈ H^{0,2}, ev_E(a) = a·id_E and σ_k(a·id_E) = a ∪ ch_k(E).
- If ch(E) = w = cω + c̄ω̄ with c ≠ 0, then Λ*V_C = Λ*W ⊗ Λ*W̄ and:
  - a∧ω = 0 exactly when a has no Λ²W̄^{0,1} component;
  - a∧ω̄ = 0 exactly when a has no Λ²W^{0,1} component;
  - the two products land in different bigraded pieces.
- So the kernel is W^{0,1}⊗W̄^{0,1}, of dimension 3·3 = 9 out of 15. Injectivity then forces
  a·id_E = 0. CORRECT.
- The corollary "summands of non-zero rank fail" is CORRECT, via block-diagonality and
  tr(a·id_{E_i}) = rk(E_i)·a.

## 4. Novelty

- **Markman survey 2509.23403, §11 (HTML).**
  - Q11.4 is as quoted: (1) is surjectivity of ev_E needed in Lemma 11.3; (2) does semi-regularity hold
    when σ_E is only injective on im(ev_E), "considering also twisted sheaves".
  - Markman notes that the object ℰ is not semi-regular for q ≥ 4 for dimension reasons, and gets
    around it with (X×X̂)/Ḡ (Prop. 11.5).
  - No mention of non-split obstructions, quaternion algebras, Brauer classes or direct sums.
  - So Σ and T are not in the survey.
- **Brosnan 2609.14169 abstract:** discriminants of hermitian forms and degenerations. No
  Clifford/Brauer formulation in the abstract (I did not read the body).
- **van Geemen 2205.00483 (spinor map), Floccari–Fu 2504.13607, van Geemen–Rapagnetta:** all are
  discriminant-1 / split constructions. In the abstracts and search results I found no non-split Brauer
  obstruction.
- **Verdicts.**
  - Lemma S: CORRECT BUT KNOWN in its ingredients: Jacobson's trace-form theorem (Scharlau Ch. 10),
    the Clifford invariant of a trace form (Knus–Merkurjev–Rost–Tignol, *Book of Involutions*;
    Lam Ch. V), and Weil surfaces as QM surfaces by (−d, −det H) (van Geemen; Birkenhake–Lange). The
    packaging "split ⇔ [B_H] = 0 ⇔ the spin module has a Q-form" is not found in print but is
    folklore-level.
  - Lemma Σ: not found. Elementary (a block-trace remark), presumably known to experts.
  - Lemma T: not found. Elementary.

## Verdicts

| item | verdict |
|---|---|
| S: Clifford/disc/Hasse computation, M_32(B_H), B_H = (−d,(−1)^n det H) | CORRECT; CORRECT BUT KNOWN ingredients (Jacobson / Scharlau Ch. 10; Lam Ch. V; Book of Involutions) |
| S: match with Markman / Brosnan Prop. 4 convention | CORRECT |
| S: "splitness enters only via Re H hyperbolic" | UNSURE (reading, not audited; consistent) |
| S: no Lagrangian / polarization / isogeny / B-field bypass of the Q-spin mechanism | CORRECT |
| S: "only bypass = second Weil factor; minimal" | GAP (B_H-linear route not excluded; it is the notebook's own Q2) |
| S: S×S×S in W6 (Landherr), QM by (−1,3) | CORRECT |
| S: A4×S2 dichotomy | GAP (minor): misses both-non-split, e.g. (−1,7) × (−1,21) |
| clifford.py | CORRECT; break test only bites at ∞; finite-place breaks I added are caught 246–303/400; brute force 330/330 |
| Σ | CORRECT (stronger: full semi-regularity forces off-diagonal Ext² = 0) |
| T (lemma) | CORRECT |
| T ("hence twisted, not a vector-bundle complex") | GAP: does not follow; θ-term remark needs k ≤ 4 |
| Novelty | S folklore / known ingredients; Σ and T not found, elementary |

Sources: [2509.23403 HTML](https://arxiv.org/html/2509.23403), [2609.14169](https://arxiv.org/abs/2609.14169),
[2509.23079](https://arxiv.org/abs/2509.23079), [2205.00483](https://arxiv.org/abs/2205.00483v2),
[2504.13607](https://arxiv.org/abs/2504.13607), [2502.03415](https://arxiv.org/pdf/2502.03415).
Extra checks: (local scratch)
