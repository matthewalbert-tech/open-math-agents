# RESULT (weil6), leaf W6: non-split Weil sixfold, K = Q(i), H = diag(1,1,1,-1,-1,-3)

**No open case is proved.** I found three precise obstructions. Two of them are new as stated, and they settle
the referee's open check on direct sums.

## Lemma S: where splitness enters Markman, exactly
- Markman needs Re H to be Q-hyperbolic. In his construction Re H = d·(,)_V on H^1(X) + H^1(X^)
  (2502.03415 eq. 3.1.2).
- Re H is the only Hg-invariant symmetric form, up to Q*. Its Clifford algebra is M_{2^{2n-1}}(B_H) with
  B_H = (-d, (-1)^n det H)_Q.
- So split ⇔ B_H = 0 in Br(Q) ⇔ the spin module H*(X,Q) has a Q-form. `clifford.py` checks this prime by
  prime: 0/400 mismatches, and 400/400 under a sign break.
- For W6, B_H = (-1,3)_Q, ramified at {2,3}.
- What this rules out:
  - **No** choice of Lagrangian, polarization, isogeny, or complex Brauer twist removes the obstruction. The
    class lives in Br(Q) and dies over C.
  - The only "bypass" is to cancel B_H with a second Weil factor. That is the open split-8-fold route, and
    it is minimal.
- Geometric meaning: at product points the obstruction is the surface factor being a QM surface by
  D = (-1,3), instead of E x E^. S x S x S (S QM by D) lies in the W6 component (Landherr).

## Lemma Σ: answers REFEREE
Take a direct sum E = ⊕E_i[ε_i] with ch(E) ∈ Q[θ]+HW. Suppose it is semi-regular, or only σ_E is
injective on the obstruction classes, which is weaker than Markman's Q11.4. Then each ch(E_i) ∈ Q[θ]+HW.
- The reason: obstructions of a direct sum are block-diagonal.
- With the referee's repaired Lemma B, no semi-regular sum or shifted sum of box products has a Weil part.
- The GRR complex with ch = N·w is therefore dead. Cross terms Ext² are irrelevant.

## Lemma T
If ch(E) is pure Weil, semi-regularity (even in the Q11.4 form) forces a·id_E = 0 for a 9-dim space of
K-invariant B-field directions in H²(O). This is why E must be twisted, not a vector-bundle complex.

## Sharpest open sub-question
- (Q1) On S x S x S, with S a QM surface by (-1,3)_Q containing Q(i), find an **indecomposable** object E
  satisfying all of:
  - ch(E) ∈ Q[θ]+HW, with HW ≠ 0;
  - σ_E injective on ev_E(HT²).
  Candidates: sheaves on graphs of elements of M_3(O_D); non-split extensions of box products.
- (Q2), equivalently: a twisted or non-commutative "Orlov half" of a QM surface, whose rational
  cohomology is the 8-dim B-module Λ*_K H¹(S).

## Confidence
- Lemma S: high. The weakest step is the standard identification of C(q)'s class with B_H, which the
  script supports locally.
- Lemma Σ: medium-high. It rests on the standard σ∘ob = v⌟ch compatibility for complexes.
- Lemma T: high.
- Novelty: medium-low. Probably known to experts, not found in print.
