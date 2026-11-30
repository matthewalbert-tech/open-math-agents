# SIGN (candT): which sign does Mukai's map carry into the candT eigenvalue?

Agent mukai-sign, 2026-11-29. Paper and literature only. Script: `sign_check.py` (stdlib, Fractions). It prints
ALL PASS. With `BREAK=1` (the minus sign in ch(I_Δ) = 1 − ch(O_Δ) dropped) checks A2, B and C FAIL, as they should.
Check D is a one-line identity that cannot fail; it is not evidence.
Tags: [R] = read this session from the source. [M] = from memory, not re-read.

## Verdict
- **The sign is minus.** If the fibres F_x are sheaves of rank r > 0, the correspondence [ch F] acts on the
  positive 3-space P = ⟨Re σ, Im σ, ω⟩ by λ = −h/r. Here h > 0 is the homothety constant of Lemma F.
- So **λ = σ1(e) < 0 is forced**. "−σ1(e)" is the right reading: f^*σ_M = hσ_S with h = −r·σ1(e) > 0.
- Lemma G's σ1(e) > 0 branch can never occur. Lemma G therefore does **not** kill the single-isometry Gepner family.
- **The concrete test e = ζ³+ζ⁻³ is live:** σ1(e) = 2cos(6π/7) ≈ −1.802 < 0, and lp_scan's sample (r = 5.5,
  v² = 4.6) is in the allowed region.
- This conclusion does not depend on any author's θ_v convention. It is derived from the geometry, and the
  conventions are then matched to it (§1).

## 1. Conventions in the literature
- **Mukai pairing**, everywhere: ⟨(r,c,s),(r',c',s')⟩ = cc' − rs' − r's, i.e. ⟨x,y⟩ = −∫ x^∨y with
  x^∨ = x0 − x1 + x2 (Yoshioka, Def. 1.1 [R]; Huybrechts, Lectures on K3 [M]).
- **Yoshioka** (math/0009001, §1.2, eq. (1.6)) [R]: θ_v(x) = −(1/ρ)[p_{M*}(ch 𝓔 · √td_X · x^∨)]_1, with 𝓔 a
  quasi-universal family of similitude ρ.
  - On x ∈ H²(X), x^∨ = −x, so **θ_v = +(1/ρ)·Ψ_𝓔**, where Ψ_𝓔(x) := [p_{M*}(ch 𝓔 · x)]_1 is the plain
    correspondence.
- **Huybrechts, Lectures on K3 Surfaces**, Ch. 10, Remark 3.7, eq. (3.3) [R]. For a fine 2-dimensional M(v) he gives
  the Hodge isometry H̃(M(v),Z) → H̃(X,Z), α ↦ q_*(p^*α · v(𝓔)). There is no dual on α. It is used only to
  deduce H²(M) ≅ v^⊥/Zv. Theorem 10.3.10 states H²(M_H(v),Z) ≅ v^⊥ for v² > 0 without a formula. [R]
- **Mukai 1987 and Huybrechts–Lehn Thm 6.1.14**: the definition uses x^∨ (or v(𝓔)^∨) [M, not re-read].
  - Note that v(𝓔)^∨ does not change the (2,2)-Künneth part, since ∨ acts by (−1)^i on ch_i. Dualizing x does
    change it.
  - So "x^∨" versions and "v(𝓔)^∨" versions differ by a sign on H². The literature is genuinely
    convention-dependent, and no single formula settles the candT sign. That is why §2 argues geometrically.
- **HL, determinant bundles** (Ch. 8) [M]: λ_𝓔(u) = det p_!(𝓔 ⊗ q^*u), and
  c1 λ(u) = [p_*(ch 𝓔 · q^*(ch u · td))]_1, with no dual.
  - The Donaldson–Uhlenbeck class is L_1 = λ(u_1), with u_1 = −r·h + χ(v·h)[pt] and h = [O_H]. It is nef and is a
    positive multiple of the L² Kähler class on the μ-stable locus [M: HL Thm 8.1.11, J. Li].
  - Its H²-input is **−r·H**. Check C below re-derives this sign independently on Hilb¹, so it does not rest on
    memory.

## 2. Derivation (convention-free)
Set-up:
- F on S×S has fibres F_x := F|_{x×S}, sheaves of rank r > 0, and f : S → M_v, x ↦ [F_x].
- Ψ(α) := p2_*(ch F · p1^*α) is the notebook's map (parameter → fibre, ν ↦ v(F_x)). Ψ^t(β) := p1_*(ch F · p2^*β)
  is its adjoint for ∫_S.
- √td changes neither the H²-block nor the H⁰-component of Ψ(ω). So ch versus v(F) is irrelevant here.
- SU(2)-invariance means Ψ|_P = Ψ^t|_P = λ·id **as maps to H̃**. In particular Ψ(ω) = λω has no H⁰ or H⁴ part.

**Route 1 (Kähler class).**
- f^*c1 λ(u_1(ω)) = [p1_*(ch F · p2^*(0, −rω, t))]_1 = −r·Ψ^t(ω) + t·c1(F^s), where F^s = F|_{S×s} and
  t is a number.
- Pair with ω:
  - c1(F^s)·ω = ∫ Ψ^t(pt)·ω = ∫ pt·Ψ(ω), which is the H⁰-component of λω, so it is 0.
  - So f^*L_1·ω = −rλ ω².
- f is triholomorphic (Lemma F), so f^*(Kähler class of M) = hω with h > 0. Hence **λ = −h/r**.

**Route 2 (transcendental part, no correction terms at all).**
- The L² hyperkähler triple on the moduli space is one fixed positive multiple of the μ-map applied to the triple
  (ω_I, ω_J, ω_K) of S. The formula Ω_X(a,b) = c·∫ tr(a∧b)∧ω_X has the same c for every X in the twistor
  sphere [M, standard].
- On T(S)⊗C the μ-map is −(positive)·r·Ψ_𝓔, because Δ = 2r·c2 − (r−1)·c1² = −2r·ch2 + c1², and c1² has no
  (2,2)-part pairing with T.
- So f^*μ(σ_S) = (h/c)σ_S gives Ψ(σ_S) = −(h/r)σ_S, i.e. the same λ.

**Sanity cases** (sign_check.py, exact):
- A1: points, v = (0,0,1), 𝓔 = O_Δ. GRR gives ch O_Δ = [Δ] − 2pt⊗pt, so Ψ = +id. Here r = 0 and the sign rule
  does not apply. Shifting 𝓔 → 𝓔[1] flips both r and Ψ; only r·Ψ is invariant.
- A2: ideal sheaves, v = (1,0,0), M = Hilb¹ = S, 𝓔 = I_Δ, h = 1. Ψ = −id, so **λ = −1 = −h/r**. ✓
- B: Yoshioka's θ_v for I_Δ is −id on H². So in his convention, for r > 0, θ_v sends the Kähler direction to the
  anti-Kähler direction.
- C: c1 λ(u_1) for I_Δ equals +H (ample), i.e. it equals −r·Ψ(H). This independently confirms the sign of the
  HL ample class.
- Mukai's fine 2-dimensional examples (M ≅ S′, 𝓔 of rank r > 0) obey the same rule: [ch 𝓔] maps T(S) to T(S′)
  as −(positive)·(the orientation-compatible Hodge similitude). This is not computed separately, because it is the
  same two-line argument.

## 3. Translation to candT
- The T-block of Ψ_tot is e, so λ = σ1(e) (σ is the e^{2πi/7}-eigenvector, as in the notebook §1).
- Lemma F gives h > 0, and Lemma G assumes r > 0 (it must, for Verbitsky's reflexive-sheaf theorem).
- Therefore **σ1(e) = −h/r < 0**, i.e. **f^*σ_M = −r·σ1(e)·σ_S** in the hyperkähler normalisation. In words:
  "−σ1(e)".
- Consistency checks:
  - The fibre ω-degree is ⟨Ψν, ω⟩ = λ⟨ν, ω⟩ = 0, which matches the notebook's opposite piece slopes.
  - Lemma L already forbade all pieces keeping ω future-pointing. λ < 0 is stronger: the rank-changing pieces
    must rotate the ω-plane past 90°. Ψ1^{±3} rotates it by 6π/7, so this is fine.

## 4. What follows for candT
- **Not "all single-isometry models dead."** Lemma G's obstruction lives entirely in the excluded branch
  σ1(e) > 0. Lemma G now only says: use e with σ1(e) < 0. lp_scan found 80 such feasible combinations.
- **The e = ζ³+ζ⁻³ test is live** (pieces B ↔ Ψ1³, A ↔ Ψ1⁻³; m = 2; conjugates ≈ (−1.802, 1.247, −0.445)).

**Next precise checks, in order:**
1. **Integral realisation of ν.**
   - Put U = H⁰⊕H⁴ inside N_η ⊕ F (with the 7-elementary gluing) so that ν = [pt] is primitive isotropic with
     isotypic norms Q_i in the feasible region.
   - Check that v = Ψ_tot ν is integral and primitive, with r > 0, v² ≥ 2 even, and h = −r·σ1(e) ≈ 1.802r.
   - For lp_scan's sample: h ≈ 9.9.
2. **Σ-class consistency.** ∫_Σ θ(α)² = λ²·r²·(normalisation)·q(α) on T_s must agree with the notebook's
   "q(e²·,·)" remark. Fix the 1/ρ normalisation and check that the numbers match exactly.
3. **Realisability of pieces.**
   - Ψ1^{±3} are orientation-preserving (rotations by ±6π/7 on both positive planes), so they come from
     autoequivalences [HMS, M].
   - Decide whether Φ(k(x)) is a shifted μ_ω-stable sheaf of rank r_i > 0 (equal ranks r1 = r2 by the notebook's
     identity). A wrong shift would flip r and with it the sign.
4. **Extension.** χ(B,A) = tr(Ψ1⁻⁶) = 6 + 3·Tr(ζ) = 3, as for k = 1. This does not force Ext¹. Find
   Ext¹(B,A) ≠ 0 by a direct computation (e.g. Bridgeland/HMS description of the kernel), then test
   ω-stability of the non-split extension with equal slopes zero.
5. **Verbitsky.** For the stable reflexive extension, re-check that c1 and c2 are SU(2)-invariant (Ψ_tot|_P = λ
   with λ < 0 is fine: invariance needs equality, not positivity).
