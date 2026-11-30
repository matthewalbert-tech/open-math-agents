# REFEREE (referee-hk) on hk RESULT.md / NOTEBOOK.md

Scope: paper and literature only. Scripts run: `rm_local.py`, `rm_check.py`, plus three independent checks of my own
(kept in my scratchpad, not in this folder). Sources fetched this session: arXiv abstracts or HTML for 2607.07528,
2501.02315, 2304.02519, 2204.00516, 2308.04865, 0907.2503, 2203.16257, 2203.09778.

## Headline: one WRONG, one GAP, two slips. No open-case claim is affected.

- **WRONG (RESULT, attack (a)).** "In the index-1 case no Kummer or OG6 bridge can exist (lattice obstruction)."
  - The Kummer half is right: by Lemma 3.1, T_Q does not embed in U^3 ⊕ ⟨−a⟩.
  - The OG6 half is false as stated. The NOTEBOOK's own claim is narrower: an obstruction exists only at an index-1
    prime p ≡ 1 (mod 4).
  - Counterexample: the RESULT's own example (D = 2, bad prime 7 ≡ 3 mod 4) DOES embed rationally in the OG6 lattice
    U^3 ⊕ ⟨−2⟩^2. Take V ⊕ ⟨7, −7d⟩ with d = 852992. The discriminants agree and the Hasse invariants agree at every
    relevant prime (also r = 14, 28, ...).
  - Harm: none to the open status. HC for the general OG6 is open, and there is no known correspondence across
    deformation types. Fix: write "no Kummer bridge; an OG6 bridge is obstructed only when some index-1 prime is
    ≡ 1 (mod 4)."
- **GAP (flagged by the author).** Lemma F in attack (b) is a sketch. It rests on R^1f_*Q = j_*(local system) and
  on End(R^1f_*Q|_U) = Q, and neither is proved for the RM X. End of the local system can be larger than End of the
  VHS. Even if Lemma F holds, it rules out only relative cycles, so it is a dead-end note, not an obstruction.
- **Slip 1 (NOTEBOOK 2.7).** ∫θ_√D·θ_1 = tr(e)tr(1) + 2tr(e) = 8·tr(√D), not 3·tr(√D). It is still 0.
- **Slip 2 (Prop C wording).** Markman's Thm 1.1 (2204.00516) has two cases.
  - Degree-preserving: the correspondence induces exactly f.
  - Degree-reversing: after cup with c_2^{n−1}, it induces a nonzero rational multiple of f.
  - Either way you get an algebraic correspondence inducing a nonzero multiple of u, which is all the span argument
    needs. The text should say "a nonzero multiple of u".

## Per item

**1. Hdg^4 = Sym^2 NS ⊕ {θ_e : e ∈ E^sa}. CORRECT BUT KNOWN.**
- H^*(K3^[2]) is exactly the Verbitsky component. Dimension check: Sym^2 of the 25-dimensional rep, minus 1, is 324,
  and the Betti sum is 1 + 23 + 276 + 23 + 1 = 324. LLV (Green–Kim–Laza–Robles) gives the same, with no other
  summands.
- H^4 = Sym^2 H^2 as Hodge structures.
- c_2 is not a new piece: it is c·q^∨ = c(q_N^∨ + θ_1), with ∫c_2α^2 = 30q(α). So θ_1 = c_2/c − q_N^∨.
- (N⊗T)^Hdg = 0, and (Sym^2 T)^Hdg = q-self-adjoint part of End_Hdg(T). Zarhin: the adjoint is the identity on a
  totally real E and complex conjugation on a CM E.
- So dim Hdg^4 = ρ(ρ+1)/2 + [E^sa : Q]. Standard (cf. the S×S case: Hodge classes in T⊗T ↔ End_Hdg(T)).

**2. Prop C (E = Q or CM ⇒ HC(X)). CORRECT, with the Slip 2 wording fix. The surface analogue is known.**
- Charles–Markman (Compositio 2013) give the Lefschetz standard conjecture B for projective K3^[n]-type. Kleiman then
  gives algebraic Künneth projectors and algebraic L^{-2}. That is exactly what Lemma A uses.
- Markman Thm 1.1 allows X = Y (see Ex. 1.7) and needs X, Y projective for algebraicity.
- U_E(Q) is Zariski dense (a torus over Q is unirational), and characters are linearly independent. So
  span_Q U_E(Q) = E. ✓
- Isometries are u with uū = 1, extended by the identity on N. ✓
- Surface analogue: HC for S×S with CM by Ramón-Marí (math/0505357), and isometries by Mukai/Nikulin (ρ ≥ 5), Buskin
  and Huybrechts. Prop C for K3^[2] follows the same way. Treat it as folklore.

**3. L10. CORRECT BUT KNOWN.**
- The blow-up formula H^4(Bl) = H^4(S×S) ⊕ H^2(S)(−1) is right, and the second summand's Hodge classes are
  algebraic.
- Transfer: α = ½π_*π^*α. ✓
- The swap acts as transpose on H^2⊗H^2 (even degrees, no sign), so invariant ↔ self-adjoint. ✓
- For a totally real E, E^sa = E, so HC(S^[2]) ⇔ HC(S×S). ✓
- Cite de Cataldo–Migliorini, J. Algebra 251 (2002): h(S^[2]) = Sym^2 h(S) ⊕ h(S)(−1). This gives the same
  equivalence at the motive level.

**4. Prop D. CORRECT. "Equivalent" means equivalent as conjectures, not as varieties.**
- What it says: HC(X), which reduces to degree 4, holds ⇔ HC_4(S^[2]) holds ⇔ every e ∈ E^sa is induced by an
  algebraic correspondence on S ⇔ (when E is totally real) HC(S×S) holds.
- Here S is any projective K3 surface with T(S)_Q Hodge-isometric to T(X)_Q.
- It says nothing about birationality or isomorphism of motives.
- Existence of S:
  - Codimension 22 − t ≥ 3 makes T_Q embed in Λ_K3,Q. Locally, the Witt index of W ⊥ −V is at least k once the
    codimension is ≥ 3, and the real signatures fit.
  - The period map is surjective, and NS has signature (1, 21 − t), so S is projective. ✓
- Witt cancellation in Λ_{K3^[2]},Q gives N_X ≅ NS(S^[2])_Q. ✓
- Markman gives f and f^{-1}, up to nonzero scalars, which is harmless. ✓
- The Beauville/incidence map T(S) → T(S^[2]) is algebraic, and inverting Z^*Z_* inside the field E is fine. ✓
- The corollary "only t ∈ {20, 21, 22} can be new" is right as an upper bound. t = 20, 21 may still embed (unchecked,
  as the author says).

**5. Lemma 3.1 and the example. CORRECT.**
- (⇐): the condition is (−d, b)_p = ε_p with ε_p = c_p(V)(−1,−1)_p(−1,−d)_p. I re-derived it from
  c_p(U^3 ⊕ ⟨−a⟩) = (−1,−1)_p(−1,−a)_p with a = db. ✓
  - At ∞: c_∞(V) = 1, giving ε_∞ = 1 and forcing b > 0. ✓
  - Product formula ✓.
  - Local solvability fails exactly where −d ∈ Q_p^{×2} and ε_p = −1. ✓
  - Serre, Cours III §2.2 Thm 4, applies as used.
- (⇒): index 3 would force Q4 ≅ H^2 by cancellation. ✓
- Example D = 2, V_E = ⟨−5+4√2, −5+4√2, −6−√2⟩:
  - Signature (2,1) at √2 ↦ +1.414 and (0,3) at the other embedding, so the trace form has signature (2,4). ✓
  - d = 852992 (positive) ✓.
  - At 7, recomputed independently with my own Gram matrix, diagonalisation and Hilbert symbol: −d is a square,
    c_7 = −1 and (−1,−1)_7 = +1, so the index is 1.
  - Cross-check by reduction mod 7: unit part ⟨1,1,1,3⟩ over F_7 has index 1, and the 7-part ⟨5,5⟩ is anisotropic.
    Total index 1. ✓
  - A direct search for b ∈ [1, 400) with V ⊕ ⟨b⟩ ≅ U^3 ⊕ ⟨−db⟩ finds none. The control U^2 ⊕ ⟨−1,−1⟩ finds many.
- Scripts: reciprocity 0/400 failures; controls behave.
- Thm K (2607.07528 HTML, §1.6), as fetched:
  - Hypothesis: X a K3 surface or K3^[n]-type with a rational isometric embedding H^2_tr(X,Q) ↪ U_Q^3 ⊕ ⟨−a⟩_Q,
    a a positive integer, or X Kum2/Kum3 or an OG6-resolution.
  - Conclusion: KS(X) is isogenous to a power of a discriminant-1 Weil fourfold, X is motivated by KS(X), and HC and
    Tate hold for X and all its powers.
  - So Thm K is exactly the Lemma 3.1 condition, and the example is NOT covered. ✓ (It is a preprint, July 2026.)
- The "structural reading" (index-1 prime ⇔ C^+(V) non-split over K = Q(√−d)) also checks locally: K_p is a field
  where −d is a non-square, and C^+ is split at ∞. I find it plausible, but it is not a proof.

**6. Lemma A. CORRECT. Fibration lemma: GAP (conditional, see headline).**
- (⇐) Hodge morphisms preserve T. The N→T block vanishes because B is nondegenerate on N and Hom_Hdg(N, T) = 0.
  The T⊗T part of Δ^*(L^{-2}⊗id)[Γ] is q(h)^{-1}θ_e. ✓
- (⇒) The Fujiki constant is 1 for K3^[2]. ∫xθ_e y = tr(e)q(x,y) + 2q(ex,y), which I re-derived, and there is no
  N-component. So the operator is q(h)^{-1}(2e + tr e), and θ_1 is algebraic. ✓
- Other 2.7 checks: ∫θ_√D^2 = tr(e*e) + tr(e^2) + tr(e)^2 = 12D ✓, θ_√D·h = 0 ✓, and the Hodge–Riemann sign is
  positive ✓.

**7. Smallest open instance (quadratic RM, t = 6, index 1 somewhere) not covered. CORRECT, as far as the fetched
statements go.**
- Varesco 2304.02519: Thm 2.9 is E ⊇ Q(√2), T = U^2 ⊕ E8(−2) (rank 12), general member only, with a Nikulin
  involution. Thm 2.15 is Q(√3), U^2 ⊕ A2^2 (rank 8). Neither is rank 6.
- Schlickewei 0907.2503: double planes branched along six lines. From memory (not re-opened), T = U(2)^2 ⊕ ⟨−2⟩^2,
  so T_Q ⊇ U^2, which has index ≥ 2 everywhere. Those cases sit inside Thm K and never reach index 1.
- Floccari 2501.02315:
  - Thm 1.2 covers S_K with T(S_K) ≅ T(K)(2) for Kum^n-type K.
  - Thm 5.11 covers any S with H^2_tr(S,Q) ↪ U^3 ⊕ ⟨−m⟩ rationally. That is the same condition, so index 1 is
    excluded.
- Floccari–Varesco 2308.04865: Kummer type only, with no K3 or K3^[n] statements.
- Missing from the frontier: Varesco 2203.09778 (HC for powers of K3 of Picard number 16) is CONDITIONAL on
  Kuga–Satake algebraicity for the family.
  - The index-1 V sits in the 4-dimensional family of K3 surfaces with T_Q ≅ V. KS algebraicity for that family would
    settle it.
  - No unconditional source for such a family was found. This is consistent with attack (a) and with Floccari–Fu
    2610.31740 calling KS for K3^[n] unknown.
- Caveat: I read abstracts and HTML summaries, not full proofs. A one-search check found no 2026 paper closing the case.

## Bottom line
- The reductions (Lemma A, Props C and D, L10) and Lemma 3.1 hold, and the example is verified.
- The open case is genuinely outside Thm K, Floccari Thm 5.11, Varesco and Schlickewei.
- Fix the OG6 sentence in RESULT, the 3→8 constant, and the Markman wording. Add de Cataldo–Migliorini, Ramón-Marí and
  Varesco 2203.09778 as citations.
- Most of Section 2 should be filed as "known or folklore, proof included", not as new.
