# RESULT (q6): rank-6 RM K3, Witt index 1, via abelian fourfolds

**Headline: the abelian-fourfold route does NOT close θ_√D, not even conditionally on Markman.** The reason is exact:
Markman controls Hodge classes on the partner fourfold B. What is missing is the link S ⇝ B, a Hodge class on the
sixfold S×B, which is not abelian. Everything else is computed and proved here. The new pieces are structural, not
a solved case.

## Answers to the four questions
1. **The partner is a type-III abelian fourfold B, KS(T) ~ B^4.** Here End^0(B) ⊇ B0, a definite quaternion algebra
   over Q with M2(B0) ≅ Cor_{E/Q} C^+(V_E). B moves on the same Shimura curve as S.
   In the example (E = Q(√2)), B0 is ramified exactly at {∞, 7}. K = Q(√−d) = Q(√−17), and 7 splits in K.
2. **T ↪ H^2(B) always**, as a Hodge structure: H^2(B) ⊇ T ⊗ B0^0, rank 18.
   B is of Weil type for every imaginary quadratic K' ⊂ B0. In the index-1 case it is NOT of Weil type for K itself,
   and T is not the rank-6 Weil piece of any Weil structure on B.
3. **The correspondence S ⇝ B is a Hodge class in H^2(S)⊗H^2(B) on the sixfold S×B.** It is the Kuga–Satake class
   itself. No HC theorem covers it, and every known link out of a K3 preserves the Witt index.
4. **Why index 1 blocks Floccari–Fu.** Index-1 primes = ramified primes of B0 that split in K (Prop 2.2). So
   "C^+(T) is non-split" ⇔ "K ⊄ B0" ⇔ "no Weil partner for the field K", and so there is no Kummer bridge. Markman
   removes discriminant limits on Weil classes of B. That is not the block: HC on B's H^4 already follows from the
   published discriminant-1 theorem plus B0-symmetry.
   **OG6 (coordinator's question).** The example does embed in U^3 ⊕ ⟨−2⟩^2. But the OG6s where HC is known are the
   resolutions of singular moduli spaces on abelian surfaces, and their transcendental lattices sit in the rank-7
   Kummer shape, so they are excluded. b_3(OG6) = 0, so there is no Jacobian route. Any S ⇝ OG6 link only makes KS for
   that OG6 equivalent to KS for S.

## What is new (probably folklore; unrefereed)
- **Prop 2.2 (computed: 960 random forms, 0 mismatches; a deliberate break fails 320/320):**
  Witt-index-1 primes of T = {p ramified in B0, p split in K}.
- **Lemma 5.1, E-twist:** T_f = (T, q(f·,·)) has the same Hodge structure, MT group and partner B, but a different
  K_f. Some totally positive f makes T_f split (example f = 3 − √2: 357 of 612 twists work).
  So the obstruction lives in the polarisation, not in the Hodge structure.
- **Prop 5.2 (conditional on Floccari–Fu Thm K, preprint):** θ_√D is algebraic on S×S if ONE nonzero Hodge morphism
  T(S) → T(S_f) is algebraic, where S_f is a K3 with T(S_f) ≅ T_f. That morphism is never a similitude, so
  Buskin/Huybrechts/Varesco cannot give it.
- **Lemma 3.2:** on H^2(B), √D is the Hodge star of the orthogonal 4-space W1⊗W2, an exceptional type-III class.
  Cup product with a Weil class of B realises it. This gives a second proof that algebraic KS implies HC(S×S).

## Sharpest open sub-question
Find any algebraic cycle on S × S_f, a product of two K3 surfaces on the same RM Shimura curve with T_f split and
T index-1, that acts on T by a nonzero element of E. Equivalently, find any algebraic cycle on S × B inducing
T ↪ H^2(B).

## Confidence
- High: Props 2.1, 2.2 and 3.1, Lemma 5.1 (script-checked), and the conclusion that Markman's theorem does not reach
  the block.
- Medium: Prop 5.2. It is sound given Thm K, which is a preprint.
- Low-medium: the OG6/MRS remark (memory) and the exact-End claim for B.
