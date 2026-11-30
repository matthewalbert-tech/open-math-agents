# RESULT (qm3): ledger Q1, X = S³, S a QM surface by D = (−1,3)_Q ⊃ Q(i)

**No open case is proved.** I found an explicit object class with a non-zero Weil part, plus obstructions that cut
down which indecomposable objects could still work. Proofs are in NOTEBOOK.md. `qm3.py` is exact and break-tested;
its outputs are in qm3.out and qm3.break.out.

## Explicit set-up (script)
- O = Z⟨1,i,j,(1+i+j+k)/2⟩ is a maximal order: discriminant 6.
- The Rosati involution x ↦ i⁻¹x̄i is positive, and K = Q(i) acts unitarily.
- H_S = diag(2,−6) ≡ diag(1,−3), so S is non-split, and S³ lies in W6.
- ρ(S³) = 21, which splits into K-weights 6 + 9 + 6.
- The Hodge classes of S³ have dimensions 1, 21, 105, 175, … and are all products of divisors.
- HW = Λ⁶V₊* ⊕ conjugate.
- **Formula:** the Weil coefficient of ch₃(L) is Pf(c₁(L)_{(2,0)}).

## New statements
1. **Explicit class with a Weil part.** Σ c_a [a*L] over 18 isogenies a ∈ Z[i] ⊂ End(S³) has ch = pure Weil
   (rank 0, ≠ 0). A variant with 22 line bundles has ch = r + cθ + w, with r ≠ 0. Both are verified by direct
   exterior algebra.
   - All 153 pairwise c₁-differences are non-degenerate.
   - At least 3 line bundles are needed.
2. **Lemma Π.** No pure-spinor object has a Weil part in Q[θ]+HW. "Pure-spinor object" means FM images of
   points: semi-homogeneous bundles, O_B ⊗ L on abelian subvarieties (including all g(S^k), g ∈ M(O_D)), their
   Poincaré/graph transforms, and rational B-twists.
   - **Corollary Π₂:** a sum of two pure spinors with a Weil part is *pure* Weil. So Markman-style secant vectors on
     the sixfold itself are pure Weil.
3. **Lemma E.** No coherent sheaf has a pure-Weil ch, because HW·θ³ = 0 while support cycles are effective.
4. **Restriction check (the referee's question).**
   - The 9 B-field classes W₊*∧W₋* never restrict to 0 on an abelian subvariety, since that would need
     H_1(B)_C ⊂ V₊.
   - Via Castelnuovo–de Franchis, they never restrict to 0 on any Z of dim ≥ 2. One degenerate sub-case is not
     closed.
   - So rank-0 untwisted objects can meet Lemma T only through the sheaf (the Arinkin–Căldăraru d₂ term), never
     through the support.
5. **Theorem C.** A 2-step cone of transversal pure-spinor pieces (line bundles included) with ch ∈ Q[θ]+HW and
   vanishing obstructions along the 9 Weil directions has no Weil part. So it is never Q11.4-semi-regular with one.
   - **C′:** for multi-step convolutions of line bundles with non-degenerate differences, the leading obstruction
     ⊕ v⌟c₁ can only be cancelled by A∞ products m_k with k ≥ 6. The proof uses Weyl inertia: around any loop the
     indices sum to ≥ 6.

## Sharpest open sub-question
Take the explicit 18 line bundles a*L on S³. Is there a ≥3-step twisted complex E of them whose higher products
m_k (k ≥ 6) cancel ⊕_a (v⌟a*l)·id in Ext²(E,E) for all 9 Weil directions v?

If yes, E is a candidate for Q11.4. If m_{≥6} vanish on these objects, every convolution of them is dead, and the
remaining untwisted channels are:
- line bundles with degenerate differences (pullbacks from quotients S³ → S^k);
- sheaves on non-abelian subvarieties, via the AC d₂ term;
- the B_H-linear route Q2.

## Confidence
- Script facts: high.
- Π, Π₂, E: high. They are elementary and probably known in spirit.
- Theorem C: medium-high. The spectral-sequence step is standard but written by me.
- C′: medium. It relies on the homological-perturbation description of d_r.
- R2: medium. The CdF degenerate case is open.
- Novelty: low–medium.
