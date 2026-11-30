# RESULT.md (k3k3): Hodge classes on S × S' for K3 surfaces

**Headline: no open case was proved.** I found two new pieces of structure, one positive and one an
obstruction, plus a sharpened open target. Overall confidence that nothing here is wrong: medium-high on the
lemmas, low on anything marked unverified.

## Frontier (verified sources; details in NOTEBOOK §1)
- HC(S×S') ⇔ every Hodge morphism T(S)_Q → T(S')_Q is algebraic.
- Known: Hodge isometries (Buskin, Crelle 2019; Huybrechts, CMH 2019). CM fields (Ramón-Marí). Similitudes
  when ρ ≥ 17 (Morrison KS plus Varesco Thm 0.3). Some quadratic-RM families: √2 and √3 via symplectic
  automorphisms (Varesco, Math. Z.), Schlickewei's 1-dim families, Floccari's generalized-Kummer K3s.
- **Any composite of similitudes through any intermediate K3s acts on T(S) as φ with φ² ∈ Q.** So for odd-degree
  RM, every known tool gives only Q·id. This is the corrected redteam Lemma 4.2, matching the referee, with the
  composite version checked.

## Sharpest open statement isolated
**Cubic RM: S a K3 with ρ = 13 and End_Hdg T(S) = E, a totally real cubic field. Is the class of one e ∈ E \ Q
in H^4(S×S) algebraic?** One e suffices: E = Q + Qe + Qe², and e² is the composite. The moduli space is a
Shimura curve of Mumford type.

## New pieces (proofs in NOTEBOOK)
1. **Twistor compatibility (Lemma B1).** After a Buskin-isometric change of S, NS contains an E-module N0 of
   signature (1,2). Let ω be its σ1-eigenvector, which is Kähler. Extend e to T ⊕ N0 by E-multiplication. Then e
   stays a Hodge class on every fibre of the diagonal twistor family of (S×S, ω). It lives on a 2-dimensional
   RM period space D4. D4 contains countably many projective cubic-RM Shimura curves and CM points. So Buskin's
   twistor/hyperholomorphic-sheaf method *can* in principle carry a non-isometric class. The cubic-RM problem
   reduces to (★): one stable, hyperholomorphic sheaf at one point of D4 whose class has a nonzero E\Q
   component. Gap: twistor-path connectivity of D4 is unverified.
2. **Obstruction to the CM-point route (Lemmas A1, A2).** At CM points the RM class is a signed sum of Buskin
   kernels for norm-one z ∈ K \ E. Each such kernel's class leaves the Hodge locus to first order along the
   family (A1; one transversality assumption). First-order obstructions add over direct sums (A2). So no direct
   sum of those kernels deforms, and Bloch semiregularity fails for them. A genuinely indecomposable sheaf is
   needed. That is the analogue of Markman's secant sheaves for Weil classes, and I could not build one.
3. **Kuga–Satake does not settle it (§5).** T sits inside H²(B) for a Mumford-type fourfold B. An exact count
   (script `mumford_count.py`) finds exactly one exceptional, non-divisorial Hodge class in multidegree (1,1,1,1)
   of B^4 (4 rational invariants against 3 divisorial). So KS turns cubic RM into HC for exceptional classes on
   powers of a Mumford fourfold. Those have dimension ≥ 8, beyond Markman's dimension ≤ 5, and the KS
   correspondence itself is not known to be algebraic at ρ = 13.
4. **Side branch, E = Q (§7).** The multipliers of algebraic similitudes form a group M(T). 2 ∈ M(T) for rank
   T ≤ 11 and 3 ∈ M(T) for rank T ≤ 7, automatically. This is Varesco's tool plus a local–global count, so it is
   not new in substance. The open examples are: rank 6, p ≥ 5 outside Floccari's families; and rank 12–13 at
   p = 2 when a Hasse obstruction blocks the Nikulin embedding.

## What I verified vs attempted
- Verified: redteam Lemma 4.1 (correct, known); Lemma 4.2 as corrected by the referee; Prop 4.3 gap (agree).
  Also Buskin's exact scope (Kähler K3s, rational Hodge isometries of H²) and Varesco Props 2.3 and 2.5,
  Thms 0.3 and 0.4.
- Attempted and failed: semiregular deformation from CM points (blocked by A2); variational/Hodge-locus
  (circular); KS (moves the problem rather than reducing it).
- Weakest steps: A1's transversality assumption; twistor connectivity of D4; the van Geemen matching of T to a
  Mumford fourfold (SPEC).
