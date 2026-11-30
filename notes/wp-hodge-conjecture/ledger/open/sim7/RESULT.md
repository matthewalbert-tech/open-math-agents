# RESULT (sim7): SIM7 stays open. Two routes are now closed with proofs, and the residual risk is cleared

**Headline: SIM7 is NOT closed.**
- **No paper found proves it.** Markman's arbitrary-discriminant theorem (arXiv 2502.03415) cannot apply even in
  principle. For L, C⁺(L_Q) = M_2(D) with D a quaternion division algebra over Q(√−2), ramified above 3. So KS(S) ~ A²
  with A a SIMPLE abelian 8-fold, not a power of a Weil fourfold. (ARGUED; End(KS) = C⁺^op is quoted from memory.)
- **None of the 12 citing papers** (Semantic Scholar list) treats K3 surfaces at Witt index 1.

## What is new (as far as I can tell; unrefereed)
1. **Brauer / twisted-sheaf route: dead (proved).**
   - Br(S)[7] twists give T(S,α) = ker(T → Z/7), with the restricted form. Tensoring with Q gives an isometry, so its
     multiplier is a square.
   - L_Q ≇ L(7)_Q, since c_7 differs. So no chain of twists or moduli spaces is even abstractly isometric to L(7) over Q.
   - Checked on 300 random α: det T_α = 288·7² every time, T_α ⊗ Q ≅ L_Q.
2. **Proposition 7I (fibrewise isogenies; proved, modulo the X_0(7) classification written out in NOTEBOOK §2).**
   - Every K3 with ρ = 16 and a fibrewise isogeny of degree n, v_7(n) odd, has disc T_Q ≡ 7 and Witt index 2.
   - There are two families: twisted X_0(7) {I1, I7, II², I0*²} and its base change {I7², I1², II⁴}. Fibres were
     computed, and the lattices were script-checked.
   - SIM7's L has disc ≡ 2, and disc is a similitude invariant in even rank. So no point of D_L with ρ = 16, special or
     not, has a 7-isogeny. This replaces the sweep's refereed-WRONG Lemma C with a correct and stronger statement.
3. **Corollary 7J.** Isometries, symplectic quotients and fibrewise isogenies, in any chain, give multipliers only in
   ⟨2,3,5,13⟩·□ on the Hodge-similarity class of L. They never give 7.
4. **Lemma 7K (proved).** L(c)_Q has no Hermitian structure over any imaginary quadratic field: disc forces Q(√−2),
   which splits at 3, where L has Witt index 1. So D_L has no CM sublocus, and CM endomorphisms give nothing.
5. **Side fact.** All ρ = 16 K3s with a 7-isogeny (van Geemen–Schütt's √7 example included) lie in the Floccari–Fu
   Thm K class (Witt index 2). The 7-isogeny world is already inside the known world. There is no "partially
   algebraic" cousin of SIM7 there, which I had hoped for: my hand computation said Witt index 1, and the script
   refuted it.
6. **Degree-7·□ rational maps S ⇢ S' (constraints proved).** Such a map is never a morphism. Its Galois closure Z has
   κ(Z) ≥ 1 (not a K3, not abelian), and for degree 7 its group is in {D_7, F_21, F_42, PSL(2,7), A_7, S_7}.

## Where each route stops
- Twisted sheaves / moduli: closed. Only isometries.
- Fibrewise 7-isogenies: closed at every ρ = 16 point of D_L, by the disc 7 ≠ 2 mismatch.
- CM loci: none in D_L.
- Non-Galois degree-7 maps (D_7 covers, etc.): OPEN. No construction and no obstruction. A 4-dimensional family would
  prove SIM7.
- Kuga–Satake for an index-1 rank-6 lattice, with KS a simple 8-fold having quaternion multiplication over Q(√−2):
  OPEN. This is the conditional route, through Varesco Thm 0.3.

## Sharpest open sub-question
Is the Kuga–Satake class on S × A algebraic, for S very general with T(S) = L and A the simple 8-fold with
End⁰ = D (D/Q(√−2) ramified above 3)? Equivalently for SIM7, using only known tools: is there a 4-dimensional family
of non-Galois degree-7·□ maps (D_7 covers or other) between K3s Hodge-similar to L?

## Confidence
- High: the twisted route, Prop 7I's discriminant (hand plus script), Lemma 7K, and §4 (i)–(iii).
- Medium:
  - completeness of the 7-isogeny classification (Euler-number count; degenerations checked by hand);
  - the vGS ρ = 16 point (taken from the paper's §7.6 equation via a fetch summary);
  - "KS(S) ~ A², A simple" (standard Clifford theory, End(KS) from memory).
- Literature search: citation list from one database, so it may be incomplete.
