# RESULT (secant)

**No open case of the Hodge conjecture is solved here.** What is new: three exact obstruction statements, one
for W6 and two for (★), plus one concrete candidate for each node with the precise property left to check.
All of it is low-to-medium novelty, but none of it is in our ledger yet.

## The tool (from Markman 2502.03415 and the ICM survey 2509.23403; read through fetch summaries)

Inputs:
- an abelian n-fold X, with V = H¹(X) ⊕ H¹(X̂) a hyperbolic lattice;
- a rational K-secant plane P ⊂ H^even(X), meeting the pure spinors exp(±√−d Θ);
- secant sheaves F1, F2 with ch(F_i) ∈ P;
- Orlov's factor-mixing equivalence Φ : D^b(X×X) → D^b(X×X̂).

Output: E = Φ(F1^∨ ⊠ F2). Its κ(E) is Spin(V)_P-invariant, so it is Hodge on the whole 9-dimensional Weil
family when n = 3, and it carries a non-zero Weil part.
- E itself is not semi-regular. Its twisted descent to (X×X̂)/Ḡ is, by Lemma 11.3, which needs ev surjective.
- The weaker criterion is Question 11.4.

Markman's hyperkähler papers do something different: universal bundles on M^[n] × S^[n], deformed along
twistor paths, give **isometries only**. Rank-1-obstruction ("atomic") sheaves are modular.

## New statements (proofs in NOTEBOOK.md)

1. **Lemma S (why the secant engine stops at split type).** For a Weil 2n-fold A, the trace form Tr H on H¹(A,Q)
   is hyperbolic ⇔ A is split. If A is non-split, the form is U^{2n−2} ⊥ an anisotropic Pfister form
   ⟨⟨−d, (−1)^n det H⟩⟩, and its Clifford invariant is the non-split quaternion algebra (−d, (−1)^n det H).
   - Every input of the tool (any X, any twist, any derived equivalence) has a hyperbolic V.
   - So the failing hypothesis for W6 is exactly this: "V_Q has a rational Lagrangian, H¹(X̂)". For the example
     Q(i), diag(1,1,1,−1,−1,−3) the anisotropic kernel is ⟨1,1,−3,−3⟩.
   - Proof: Landherr + Jacobson.
   - Checked by `lemma_s_check.py`: local invariants against the norm test, 400/400 agreement. A deliberate
     control (the split form) flips the answer.
2. **Lemma M (for (★)).** O'Grady-modular and atomic sheaves on K3^[n]-type varieties have Δ ∈ Q q^∨ on Sym²T.
   So their E\Q component is identically zero. "Modular" is exactly the wrong condition. What is needed is
   "G-modular", with Δ ∈ E·b_V^∨ ⊕ Sym² N1.
3. **Lemma R (for (★)).** Box products and their images under product-type equivalences have T⊗T part of rank
   ≤ 1. Any Hodge T⊗T class at a general cubic-RM point has rank 9. K3s have no group law, so there is no
   analogue of Orlov's factor-mixing Φ. That is step (iii) of the tool, and it fails.
   - Also, e is a symmetric tensor, while Markman's spinor squares live in ∧*V.
4. **Which hyperkähler varieties can carry (★).**
   - Kummer type is excluded (rank T ≤ 5), and so is OG6 (rank T ≤ 7). That rules out "a generalized Kummer
     from Kuga–Satake".
   - Only K3^[n] or OG10 types are possible.
   - On X = S^[2]: (★) ⇔ the class ê ∈ Sym² H²(X) = H⁴(X) is algebraic. Its Hodge locus is the 2-dimensional
     D4 inside the 21-dimensional Def(X).

## Candidates and where each stops

- **W6-a (Markman's sheaves on X×X̂):** dead, by Lemma S.
- **W6-b (lift to a split eightfold A6 × S2, n = 4):** Lemma S does not obstruct it. It stops at Markman's
  Q11.4 for secant ⊠₂ objects on X × X̂ with X an abelian fourfold. His §12 example needs n ≥ 6.
- **W6-b′ (sums ⊕F_i⊠G_i[ε_i] at A4 × S2):** the Chern character is fine (weil/REFEREE). It stops at
  semi-regularity cross terms Ext²(E_i, E_j), which are unchecked.
- **W6-c (twistor):** HW stays Hodge along twistor lines inside the non-split component. It needs one ω-stable
  bundle on a non-algebraic Weil 6-torus with an HW part in ch3. None is known.
- **(★) Candidate T:**
  - Setting: S_s × S_s at a CM point s ∈ D4, with ω ∝ the σ1-eigenvector of N_s.
  - Object F: a non-split iterated extension of Buskin kernels for norm-one z_i ∈ K \ E, twisted by
    L_i = a_i ⊠ b_i with a_i, b_i ∈ N_s.
  - Its (2,2) class is Σ c_i z_i + Σ r_i a_i⊗b_i = e + SU(2)-invariant terms. This is achievable.
  - **The property to check is ω-stability of F.** Then Verbitsky makes F hyperholomorphic, and it deforms
    through D4 (twistor-connected, by k3k3/REFEREE) to a projective cubic-RM point, where GAGA gives (★).
  - It stops there. Ext¹ non-vanishing, stability, integrality (minimal rank) and Brauer compatibility are not
    checked. Equal-slope extensions are never stable, so the twists are essential.

## Dependence on "indecomposable" (per the coordinator's correction)

- Lemmas S, M, R and item 4 do **not** depend on it.
- W6-b′ is exactly the decomposable route, and it is open, not excluded.
- For (★), "indecomposable" is replaced by the stronger, checkable requirement "stable". Polystable sums are
  excluded only via an unverified heuristic about Verbitsky's L² argument.
- The claim "a secant-type indecomposable object is needed" remains the likely route, but it is not proved for
  either node.

## Sharpest open sub-questions

- (W6) Does Question 11.4 hold for one secant ⊠₂ object on X × X̂ with dim X = 4?
- (★) Is there an ω-stable twisted extension as in Candidate T on S_s × S_s?

## Confidence

- Lemma S: high. It is classical arithmetic, and its novelty is only as the stated reason.
- Lemmas M and R and the rank count: medium-high.
- The tool description: medium. It comes from fetch summaries, not line reading.
- Candidate T: speculative. It is a well-posed target, not evidence that the object exists.
