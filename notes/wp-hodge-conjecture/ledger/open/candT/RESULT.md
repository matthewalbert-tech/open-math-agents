# RESULT (candT)

**No proof of (★). Candidate T as literally stated fails, at the cohomology level, before any stability question.
A repaired version T′ passes the cohomology checks. One fibre-vector test (Lemma G) kills T′ under one sign
convention I could not settle.** Script: `candT_check.py` prints ALL PASS; its deliberate break FAILs 2 checks.

## By task
1. **Explicit point: done.**
   - E = Kim–Roush field = Q(ζ7)^+ (disc 49), and K = Q(ζ7).
   - T_s = Z[ζ] with Tr(α x ȳ), α = η/(2−η)². It is even, det 7, signature (2,4), and ζ acts trivially on the
     discriminant group.
   - So z_i = ζ^k are realised by a non-symplectic automorphism g of order 7. The kernels are graphs: rank 0,
     untwisted.
2. **The class.**
   - Literal T fails (Lemma U): the NS-block of line-bundle twists of graph kernels is m·id, but SU(2)-invariance
     needs σ1(e) = m.
   - More generally (Lemma L), some piece must be a rank-changing Fourier–Mukai transform on ω.
   - Repaired T′ passes: pieces realising Ψ1^{±1}, with Ψ1 = ζ on T_s ⊕ (two K-lines in the algebraic Mukai
     lattice). Then Ψ1 + Ψ1^{-1} is exactly SU(2)-invariant with V-part e = η.
3. **Integrality and Brauer.** Trivial for literal T: integral, untwisted. For T′ it is plausible (7-elementary
   gluing) but not constructed.
4. **Ext¹.**
   - Graph pieces: Ext¹ = 0 at transversal isolated fixed points; χ = 17, all in Ext².
   - T′: χ(B,A) = 3, which does not force Ext¹.
5. **Slopes and stability.** T′'s pieces have opposite ω-slopes automatically, so no twist is needed. Stability is
   not decided.
6. **Verbitsky.** Needs a reflexive stable sheaf with c1 and c2 SU(2)-invariant. Literal T fails (torsion and c2).
   For T′, c1 and c2 are fine; stability is unknown.

## New, checkable statements
- **Lemma F.** A hyperholomorphic F on S×S gives a trianalytic K3 Σ ⊂ M_v(S,ω) with S → Σ a homothety. So the
  fibres need v(F_x)² ≥ 2.
- **Lemma G.** In every single-isometry Gepner model (pieces Ψ1^{k_i}, multiplicities ≥ 0), σ1(e) > 0 and r > 0
  imply v² ≤ 0. Dead. With σ1(e) < 0 it is feasible (e.g. e = ζ³+ζ^{-3}).
- Correction to secant: the complement W of T_s in V has E-rank 2, not 1.

## Sharpest open sub-question
- Settle the sign: does a hyperholomorphic family force λ = σ1(e) > 0 (f^*σ_M = hσ_S, h > 0, through Mukai's
  θ_v)?
  - If yes, then single-isometry kernels cannot work. One needs pieces from ≥ 2 non-commuting Gepner isometries.
  - If no, then: is the Ψ1-kernel for e = ζ³+ζ^{-3} a sheaf, and is a non-split extension of it ω-stable?

## Confidence
- Lemmas U, L, G and §1: high. The checks are exact, or proofs written in full.
- Lemma F: medium. It is standard hyperkähler facts, used from memory.
- The sign question: open.
