# REFEREE.md  (referee-k1, on open/a8-kappa Job 1)

Scope: RESULT.md and NOTEBOOK.md §1 (Job 1, A8), against RUNG.md P2-3 and GAP-LEDGER.md (A8, F1, F2c, F3).
Paper and literature only. Job 2 (RUNG 2.8a) was not in scope and is not refereed here.
Tags: (lit) = abstract or ar5iv text read this session; (memory) = not opened.

## Verdicts first

| # | Item | Verdict |
|---|------|---------|
| 1 | Lemma K1 | CORRECT BUT KNOWN. Every line checks. The B_2 part is Charles, Prop. 8, restated as Charles–Markman Thm 2.3 / Cor 2.4. The "onto" hypothesis is not needed. |
| 2 | X_0 in S × A | CORRECT, with two fixes. (a) The citation is WRONG: math/0703005 is by Ramón-Marí and does not say what is claimed. (b) "General type ⇒ not a product" is a non sequitur; the Albanese argument below fixes it. |
| 3 | Corollary K3 | GAP in the labels. The algebra is correct, but the targets are mislabelled: only the surface case is F3. The abelian case is HC on an abelian 2g-fold, which is F1 only when g = 2. The K3^[n] case is HC on Z × Z, not F2c. |
| 4a | Double cover, ample branch | CORRECT and KNOWN (Esnault–Viehweg vanishing / Lefschetz for cyclic covers). |
| 4b | Double cover, non-ample branch | WRONG as stated (counterexample below). The A8 conclusion survives through a stronger form of K1. |
| 5 | Novelty | K1 is a standard remark (Charles 2010; Charles–Markman 2013 §2; Arapura 2006 "motivated by"). The new part is only the explicit pure Künneth class and the pseudo-inverse trick. |

Recommendation: **apply the ledger change with modification** (exact wording at the end).

## 1. Lemma K1, line by line

- **(0) π_T.** The projector onto NS_Z along T_Z is x ↦ Σ Q_Z(x, D_i^*) D_i. Its class is Σ (D_i^* h^{z−2}) ⊗ D_i, which is algebraic. The identity on H^2 is the Künneth projector π_2, which is algebraic by C(Z). C(Z) follows from B(Z) (Kleiman 1968, memory), and is known anyway for surfaces and abelian varieties. OK.
- **(1) T(X) = Γ_* T_Z.**
  - The projection of Γ_* T_Z to NS(X) is a Hodge morphism to a sum of copies of Q(−1).
  - T_Z is polarizable, hence semisimple, and has no rational (1,1) class. So that projection is 0.
  - The decomposition t = n + t' then forces n ∈ NS(X) ∩ T(X) = 0.
  - Codimension bookkeeping: Γ has dimension 4 in Z × X, and Γ^t maps H^6(X) → H^{2z−2}(Z). OK.
- **(2) M is self-adjoint.** I recomputed Q_Z(Mx, y) = ∫ L^{z−2}Λ_Z w · π_T y = ∫_Z Γ^*(h^2 Γ_*π_T x) π_T y = q_X(Γ_*π_T x, Γ_*π_T y). It is symmetric, so M is self-adjoint. Two points the notebook leaves implicit:
  - All degrees are even, so there are no signs.
  - The only part of B(Z) used is that the inverse of L^{z−2} on H^2, composed with π_2 and π_{2z−2}, is algebraic.
  
  OK.
- **(3) Pseudo-inverse.**
  - T_Z ⊂ h_Z^⊥ = P^2(Z), and Hodge–Riemann makes Q_Z non-degenerate on every sub-Hodge structure. So T_Z = K ⊕ K'.
  - The kernel of M contains NS_Z ⊕ K, and the image of M lies in K' (because Q_Z(Mx, k) = 0).
  - M restricted to K' is injective, since Q_Z(Mx, y) = B(x, y) and B is non-degenerate on K' (q_X is non-degenerate on T(X) ⊂ P^2(X)).
  - Hence M = 0 ⊕ 0 ⊕ (an isomorphism of K'), with minimal polynomial t·g(t), g(0) ≠ 0.
  - The formula for N is right: N inverts M on K' and is 0 on NS_Z ⊕ K.

  **Splitting question:** no algebraic splitting is needed beyond this. NM is the algebraic projector onto K', obtained as a polynomial in M. The splitting T_Z = K ⊕ K' is used only to verify the construction, not to build it. OK.
- **(4) τ = N∘Λ_Z.**
  - On L^{z−2}(Mx) with x ∈ K': Σ u^b Q_Z(u_b, Mx) = Σ u^b B(x, u_b) = x = N(Mx).
  - On NS_Z ⊕ K both sides vanish, because K' ⊥ NS_Z and K' ⊥ K.
  - The class of N∘Λ_Z∘π_{2z−2} lies in H^2 ⊗ H^2 and is algebraic. OK.
- **(5) Push-forward.** Γ_*u_b and Γ_*u^b are q_X-dual bases of T(X), by the isometry in (3). Restricting to the diagonal gives Δ_X^* = κ_T. OK.

**Strengthening the notebook misses: "onto" is unnecessary.**
- H^2(X) = NS(X) ⊕ T(X), and the two parts are q_X-orthogonal.
- So q_X^∨ = q_NS^∨ + q_T^∨. Here q_NS^∨ = Σ D_i ⊗ D_i^* is always algebraic, and q_T^∨ = (Γ×Γ)_*τ by (5).
- So "T(X) ⊂ im Γ_*" alone already gives B(X) in degree 2.

**Further strengthening (used in §4).**
- T(X) is the smallest rational sub-Hodge structure containing H^{2,0}(X).
  - Its q_X-complement is a rational structure of pure type (1,1), so it lies in NS. That gives T ⊂ T_min.
  - Conversely H^{2,0} ⊥ NS for type reasons, so T_min ⊂ T.
- So K1 applies as soon as H^{2,0}(X) ⊂ Σ_j Γ_j* H^{2,0}(Z_j) for varieties Z_j with B.

**Known (lit, Charles–Markman, Compositio 149 (2013), §2, read via ar5iv):**
- Thm 2.3 (credited to Charles, arXiv 1002.5011, Prop. 8): B holds in degree i for X if and only if there is a disjoint union S, of dimension ≥ i and satisfying B in degrees ≤ i−2, with a cycle inducing a surjection H^{2l−i}(S) → H^i(X).
  - For i = 2 the condition on S is empty.
- Cor 2.4: it is enough to be onto modulo algebraic classes and products of lower-degree classes.
- So "Γ_* hits T(X) ⇒ B_2(X)" is exactly Cor 2.4 for i = 2. Γ_*∘L_Z^{z−2} supplies the correspondence from H^{2z−2}(Z).

What K1 adds: an explicit cycle class that is pure of Künneth type (2,2) and restricts on the diagonal to κ_T.
- This matters when H^1(X) ≠ 0, as for X_0. A bare B_2 cycle can carry H^1 ⊗ H^3 Künneth components whose diagonal restriction is not obviously algebraic.
- That is RUNG P2-3 item 5's own caveat.
- K1 removes the caveat whenever its hypothesis holds. Arapura's "motivated by", in Adv. Math. 207 (2006) (lit, abstract), is the same idea at the motive level.

## 2. X_0 = complete intersection of two ample divisors in W = S × A

- **Lefschetz.** This is applied twice, from dimension 6 to 5 to 4.
  - H^i(W) ≅ H^i(X_0) for i ≤ 3.
  - H^4(W) → H^4(X_0) is injective.
  - The "dimension ≥ 3" condition holds, since dim X_0 = 4.
- **Hodge number.** h^{2,0} = h^{2,0}(S) + h^{1,0}(S)h^{1,0}(A) + h^{2,0}(A) = 1 + 0 + 6 = 7. CORRECT. Note also that q(X_0) = 4.
- **General type.** K_{X_0} = (D_1 + D_2)|_{X_0} is ample. CORRECT. This rules out abelian and HK.
- **Not a product.** "General type, so not a product" is a non sequitur, since a product of general-type varieties is of general type. Fix:
  - pr_A : X_0 → A is generically finite and onto, because S ∩ D_1 ∩ D_2 is a finite set of points.
  - Its image generates A, which is simple, so it factors through the Albanese of X_0.
  - If X_0 = X_1 × X_2, the Albanese map factors through one factor X_1 (A is simple), so X_2 has dimension 0.
- **Not from one threefold.** The wedge of two 2-forms from A is a non-zero 4-form on X_0 (injectivity of H^4, or simply generic finiteness of pr_A). So the 2-forms do not all come from a single threefold. CORRECT. The caveat about sums of pull-backs is honestly stated.
- **B(X_0).**
  - The citation is WRONG. arXiv math/0703005 is J. J. Ramón-Marí, "On the Lefschetz standard conjecture" (lit, abstract). The abstract proves that Λ_X − p^{n+1} is algebraic when B holds for the generic fibre of a Lefschetz fibration. It says nothing about stability under products or hyperplane sections. The "Maré" summary is not supported.
  - The correct route:
    - B holds for surfaces (memory) and for abelian varieties (Lieberman, memory).
    - B is stable under products (Kleiman 1968, memory; compare Charles–Markman Lemma 2.2(2), lit).
    - Lefschetz gives H^i(X_0) = H^i(W) for i ≤ 3. With B(W), Charles–Markman Thm 2.3 then gives B(X_0) in degrees 0 to 3, which is all of B for a fourfold.
  - So B(X_0) is KNOWN, but not by the cited paper.
- **κ-classes on X_0.** I checked these directly.
  - T(S) ⊥ H^2(A) for q_X, because the cross term is ∝ (a·h_S)(∫ bθ^3).
  - T_A = θ^⊥ = Λ^2_0 H^1(A). This is irreducible for Sp_8 (memory) and equals the transcendental part when NS(A) = Qθ.
  - Hom(T(S), T_A) = 0, so E^+ = Q × Q.
  - κ_{T(S)} is pulled back from S: q_X on H^2(S) is proportional to the cup product on S. So it is a multiple of [pt × A]|_{X_0}, which is algebraic by elementary means.
  - Then κ_{T_A} = κ_T − κ_{T(S)}. CORRECT.
  - "K1 blockwise" in the notebook is not literally K1, but this direct argument (or K3 with ẽ a Künneth projector of S × A) covers it.

## 3. Corollary K3

The algebra is correct: (Γ×Γ)_*((ẽ⊗1)τ) = Σ e(e_a) ⊗ e^a. So κ_e is algebraic whenever ẽ ∈ End_HS(K') is algebraic on Z × Z. This is a sufficient condition only, which is acceptable under the ledger's "REDUCES-TO" usage.

**GAP in the identification of the target nodes.**
- **Z a surface, or a disjoint union or product of regular surfaces.** The Künneth pieces of ẽ are Hodge classes in H^2(S_i) ⊗ H^2(S_j). Their algebraicity is a statement on S_i × S_j: **F3**. CORRECT.
- **Z abelian of dimension g.** ẽ is a degree-4 Hodge class on the abelian 2g-fold Z × Z. This is F1 (abelian fourfolds) only when g = 2.
  - For the natural block A, a fourfold, the target is degree-4 HC on an abelian 8-fold, which is outside the d = 4 tree.
  - Partial cover: the part of ẽ induced from End(H^1) is algebraic by graphs (Lieberman-type, memory).
- **Z of K3^[n] type.** ẽ lives on Z × Z, an eightfold. F2c is the fourfold statement "κ_e on Z is algebraic".
  - K3 applied with X = Z shows that "ẽ algebraic on Z × Z" implies F2c.
  - The converse is not shown. So the reduction is to a node stronger than F2c, not to F2c.
- **Scope.** K3 applies only to X covered by K1. Fourfolds whose H^{2,0} is not reached from B-varieties keep the original A8 question.

## 4. Double covers X → W = S × S′ (K3 surfaces), branched along a smooth D ∈ |2L|

- **(a) Ample L.**
  - The anti-invariant part is H^q(W, Ω^p_W(log D) ⊗ L^{−1}). It vanishes for p + q < 4 (Esnault–Viehweg, memory).
  - So H^2(X) = π^*H^2(W), and K1 applies with Γ = the transposed graph of π.
  - CORRECT, KNOWN.
- **(b) Non-ample L.** The claim "non-ample branch ⇒ fibre products, and the 2-forms come from S and S′" is **WRONG as stated**.
  - **Counterexample.**
    - Take elliptic fibrations ψ : S → P^1 and φ : S′ → P^1, and L = ψ^*O(2) ⊠ φ^*O(2). L is nef, not big, and not ample.
    - The anti-invariant part of H^{0,2}(X) is H^2(W, L^{−1}), which by Künneth contains H^1(S, ψ^*O(−2)) ⊗ H^1(S′, φ^*O(−2)).
    - Leray, with R^1ψ_*O_S = O(−2), gives H^1(S, ψ^*O(−2)) = H^1(P^1, O(−2)) = C. Hence the anti-invariant part of H^{0,2}(X) has dimension 1 and h^{2,0}(X) = 3.
    - The new 2-form comes from Y_0, the double cover of P^1 × P^1 branched along a general (4,4) curve, which is a K3 surface. X = W ×_{P^1×P^1} Y_0.
    - D is smooth when the branch curve B_0 is transverse to the finitely many fibre lines over critical values.
    - So the 2-forms do not all come from S and S′.
  - **The notebook's own example is fine.** For L = L_1 ⊠ φ^*O(1) with L_1 ample, Kodaira vanishing on S gives H^2(W, L^{−1}) = 0. So in that case there are no new 2-forms, and the notebook's conclusion is right there.
  - The general claim "non-ample branch ⇒ fibre product" is also false: a big and nef L does not factor through a map.
  - **A8 still survives**, through the strengthening in §1:
    - If H^2(W, L^{−1}) = 0, which covers every big and nef L by Kawamata–Viehweg, then T(X) ⊂ π^*H^2(W). The anti-invariant H^2 is then of pure type (1,1), hence in NS, and q_X-orthogonal to the invariant part.
    - In the elliptic × elliptic case, T(X) ⊂ π^*H^2(W) + p^*H^2(Y_0), with Z = W ⊔ Y_0. Pull-back of 2-forms along the dominant map X → Y_0 is injective, and the dimensions match.
    - In both cases κ_T is algebraic and B_2(X) holds.
  - A general non-ample L is not written out. I expect the same pattern: H^2(W, L^{−1}) comes from the Iitaka base. This is ARGUED, not proved.

## 5. Novelty

K1's B_2 content is standard:
- Charles, arXiv 1002.5011, Prop. 8 (lit, cited via Charles–Markman);
- Charles–Markman, Compositio 149 (2013) 481–494, Thm 2.3 and Cor 2.4 (lit, ar5iv);
- Arapura, Adv. Math. 207 (2006) 762–781 (lit, abstract), for B on varieties motivated by curves and surfaces through dominating correspondences;
- Kleiman 1968 for products and C (memory).

"κ_T is algebraic when B_2 holds" is already in RUNG P2-3 item 5. RESULT should credit these sources and call K1 "a self-contained version, with a pure Künneth (2,2) class". It should not be called new.

## Proposed ledger change (modified)

Replace the row "D4 for κ-classes" (rank 8, A8) with:

> **κ_T: KNOWN for every explicit fourfold tried** (complete intersections and ample or big-and-nef cyclic covers in products of surfaces and abelian varieties, finite quotients, Hilbert schemes, moduli of sheaves, Fano schemes of lines, X_0 ⊂ S × A), whenever H^{2,0}(X) is reached by correspondences from B-varieties. Reference: Charles–Markman 2013 Cor 2.4, made explicit by K1 (a8-kappa, refereed). No explicit X outside this class is known. That is a search claim, not a theorem.
>
> **κ_e: OPEN-BUT-REDUCES-TO** algebraicity of ẽ on Z × Z:
> - **F3** when the blocks are surfaces;
> - HC for degree-4 classes on the abelian 2g-fold Z × Z when the blocks are abelian (**F1** only for g = 2);
> - HC on Z × Z when the blocks are of K3^[n] type (implies F2c; not equivalent to it).

Also:
- Drop the Maré / math/0703005 citation.
- Delete "non-ample branch ⇒ 2-forms from S and S′" (counterexample in §4b).
- Leave A8 itself marked DEAD as a source of explicit open test cases.

## Sources read this session
- https://arxiv.org/abs/math/0703005 (Ramón-Marí, abstract)
- https://arxiv.org/abs/math/0501348 (Arapura, abstract)
- https://ar5iv.labs.arxiv.org/html/1009.0413 (Charles–Markman, §2)
- https://arxiv.org/abs/1002.5011 (Charles, abstract)
