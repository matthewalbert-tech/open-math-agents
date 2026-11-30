# RESULT.md  (a8-kappa)

## Verdicts first
- **Job 1 (ledger A8, κ-classes on fourfolds with new 2-forms): DEAD LEAF.** I found no explicit fourfold that
  has T(X) ≠ 0 and where B in degree 2 is open. The fourfold I built that meets every other A8 condition, and both
  of the ledger's candidate families, are covered by a known case. κ_T is algebraic on all of them. The
  off-diagonal classes κ_e reduce to the existing open nodes F2c, F3 and F1. Nothing new about the Hodge
  conjecture itself.
- **Job 2 (referee of RUNG 2.8(a), surface fibrations with p_g = 0 fibres): GAP, now CLOSED, so CORRECT with the
  patch.** The gap is at the sentence "...relative divisors D_i ... whose fibre classes are flat sections
  trivializing R^2 over V'". The fibre classes are flat sections, but nothing shows they equal the chosen [C_i] and
  so span R^2. A multisection can pick up monodromy translates of [C_i]. Repair: R^2 has finite monodromy. It
  preserves the integral lattice, fixes h, and the intersection form is negative definite on h^⊥, because H^2 is
  all of type (1,1) when p_g = 0. Pass first to the finite étale cover that makes R^2 trivial. Then every curve in
  one Hilbert-scheme component has the same class, and the D_i span R^2. Every other line checks. G1 is only the
  multiplicativity of the Leray spectral sequence, which is textbook (add a citation). G3 does not concern (a).
  Side note on (b), which I did not referee: G3 is not needed. On an affine curve, Artin vanishing makes H^1 right
  exact, so no splitting of the local systems is required.

## What is new (Job 1)
**Lemma K1 (proved line by line in NOTEBOOK §1.1).** Let X be a fourfold and Z a variety satisfying B and C. Suppose
an algebraic correspondence Γ gives Γ_* : H^2(Z) → H^2(X) whose image contains T(X). Then κ_T(X) is algebraic. If
Γ_* is onto, B(X) holds in degree 2. The proof is:
- build the self-adjoint algebraic operator M = π_T Λ_Z Γ^* L_X^2 Γ_* π_T;
- show 0 is a semisimple eigenvalue of M, so its pseudo-inverse is a polynomial in M;
- the class of the pseudo-inverse is the dual form, and restricting it to the diagonal gives κ_T.

Consequences:
- **K2.** κ_T is algebraic in each of these cases:
  - X is dominated by a variety with B;
  - X is a complete intersection or an ample-branch cyclic cover in a variety with B;
  - T(X) comes from a surface, abelian variety or hypersurface through a universal-sheaf or incidence
    correspondence.
- **K3.** κ_e is algebraic once the transported endomorphism ẽ is algebraic on Z × Z. For surface blocks this is
  exactly F2c/F3.

**Explicit fourfold.** X_0 = a general smooth complete intersection of two ample divisors in S × A, with S a K3
surface with End T(S) = Q and A a very general abelian fourfold.
- It has h^{2,0} = 7.
- It is of general type, so it is not a product, not abelian and not HK.
- Its 2-forms do not all come from one threefold. The wedge of two 2-forms from A is a non-zero 4-form, and 4-forms
  pulled back from a threefold vanish.
- B(X_0) is known in the literature: B holds for surfaces and abelian varieties and is stable under products and
  smooth hyperplane sections (Maré, arXiv math/0703005; I saw only a search summary).
- Here E^+ = Q × Q, so every κ-class on X_0 is algebraic.

The ledger's double-cover candidates:
- With an ample branch divisor, H^2(X) = H^2(S × S'), so they are covered by K2.
- With a non-ample branch divisor they become fibre products, and the 2-forms come from S and S'. This step is
  argued, not checked line by line: the fixed-part step is not written out.

## Sharpest open sub-question isolated
κ_T is a genuine consequence of B in degree 2 and nothing weaker that I could find. Restricting to a surface section
embeds (H^2(X), q_X) isometrically into H^2(S), but the reverse degree-0 map needs Λ, which is B itself.

So the open content of κ_T is B_2 for a fourfold whose H^2 is not known to come, through a correspondence, from a
variety with B. I know no explicit such fourfold. Any construction from known blocks (surfaces, abelian varieties,
K3^[n], hypersurfaces) is caught by K1.

Recommendation for the ledger:
- demote rank-8 row "D4 for κ-classes" to "κ_T: known for every explicit X; κ_e: OPEN-BUT-REDUCES-TO {F2c, F3, F1}";
- mark the F0 member "surface fibrations with p_g = 0 fibres" (RUNG 2.8a) as refereed, correct with patch (R),
  pending a second referee if the ledger rule requires one.

## Confidence
- K1: high. Its only black boxes are B ⇒ C and the B-form of Λ, both classical (from memory).
- The 2.8(a) verdict: high.
- "No explicit B-unknown example exists": medium. This is a search-and-construction claim, not a theorem.
- Literature tags: Maré and Arapura were seen at search or summary level only. Verify them before filing.
