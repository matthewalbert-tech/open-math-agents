# REFEREE (referee-q6) on q6 RESULT.md / NOTEBOOK.md

Scope: paper and literature only. Scripts run with `python3 -I`: `b0_check.py`, `twist_check.py`, `hodge_B.py`, all
reproduce their printed claims. My own checks are in my scratchpad (`ref_q6.py`), not in this folder. Sources fetched
this session: arXiv abstract of math/0609839 (van Geemen); the abstract and ar5iv text of 1906.10157 (Y. Zhu); a
search snippet for 0907.2503 (Schlickewei). The van Geemen PDF could not be read here (no PDF tools, and no installs
allowed), so the claims about it rest on memory plus Zhu's and Schlickewei's summaries of it.

## Headline: no WRONG. One overstated hypothesis (Prop 5.2), one GAP (an "equivalently"), two slips.

- **Prop 5.2 does not need Thm K. The statement is true unconditionally, by a one-line argument.**
  - If γ: T(S) → T(S_f) is algebraic, then so is ᵗγ∘γ. With γ = g ∈ E^×, ᵗγ∘γ = f g^2 ∈ E.
  - f g^2 ∈ Q would force N(f) to be a square, so K_f = K. That is impossible when T is index-1 and T_f is split
    (Prop 2.2). So ᵗγ∘γ is already a non-rational element of E acting algebraically on T(S), and θ_√D follows.
  - The Thm K input (e = √D algebraic on S_f) is never used.
  - Check: for f = 3 − √2, f g^2 is irrational for every g = a + b√2 with |a|, |b| ≤ 30.
  - So this is not a "new conditional reduction". It is an unconditional, elementary observation, and it says nothing
    about whether S × S_f is easier than S × S (the author agrees).
- **GAP (RESULT, "Sharpest open sub-question").** "Equivalently, find any algebraic cycle on S × B inducing
  T ↪ H^2(B)" is not proved.
  - S×S_f ⇒ S×B needs an algebraic S_f ⇝ B. Thm K, as fetched by the hk referee, gives "S_f motivated by KS(S_f)" and
    HC for powers of S_f. It does not give an algebraic cycle on S_f × KS(S_f).
  - S×B ⇒ S×S_f needs an algebraic B ⇝ S_f.
  - Fix: state them as two separate sufficient conditions for θ_√D. Each one implies θ_√D (Prop 5.2 as corrected
    above, and Lemma 3.2).
- **Slip 1 (RESULT item 4).** RESULT says HC on B "already follows from the published discriminant-1 theorem plus
  B0-symmetry". That B has discriminant 1 for K' = K_f comes from Thm K (preprint) applied to T_f, as the NOTEBOOK
  correctly says. RESULT should say "follows from the discriminant-1 theorem + Thm K (preprint), or from Markman
  2502.03415 (preprint)".
  - Also check the citation of the discriminant-1 theorem. I believe the algebraicity of Weil classes on
    discriminant-1 Weil fourfolds is due to Markman (arXiv 1805.11574, JEMS). The attribution to Floccari–Fu
    2504.13607 was not verified here.
- **Slip 2 (Prop 5.2 proof).** "Thm K gives HC for S_f^[2] … hence HC(S_f×S_f) (L10)." For a K3 surface X, Thm K gives
  HC for X and all its powers directly, so L10 is not needed. The point is moot anyway (see the first bullet).

## Per item

**1. KS partner (Prop 2.1): CORRECT BUT KNOWN.**
- Over C, C^+(V_{σ1}) ⊗ C^+(V_{σ2}) ↪ C^+(T_C), because even parts of orthogonal summands commute. Galois descent
  then gives Cor_{E/Q} C^+(V_E) ↪ C^+(T) (dimension 16 inside 32).
- At ∞: M2(R) ⊗ H = M2(H), so Cor ≅ M2(B0) with B0 definite. The simple module has dimension 8, which gives the
  fourfold, and KS (a 16-fold) ~ B^4. The type-III domain is SO*(4)/U(2), which is 1-dimensional, as claimed.
- B0 for the example, recomputed by hand:
  - Q = (−a1a2, −a1a3)_E = (−1, −a1a3)_E, since a1 = a2.
  - 7 splits in E. N(a1) = −7 and N(a3) = 34, so a1 has odd valuation at exactly one of the two places over 7, and
    −1 is a non-square mod 7. So Q is ramified at exactly one place over 7: inv_7(B0) = 1/2.
  - Real places: split at σ1; ramified at σ2 (−a1a3 < 0). 17: −1 is a square mod 17, so split.
  - The place over 2 is split, by parity.
  - So B0 is ramified exactly at {∞, 7}. −17 ≡ 4 = 2^2 (mod 7), so 7 splits in K = Q(√−17). ✓
- The C^+ generators (e1e2)^2 = −a1a2 and (e1e3)^2 = −a1a3 are correct.
- **The "assumed" End^0(B) = B0 is provable.** For the general member MT(T) = Res SO(V_E) (Zarhin). Then
  MT(B) = G_m·G~, and the commutant of G~ on H = W1⊗W2⊗U is End(U), which descends to B0. Upgrade it from
  "assumed".
- Literature:
  - van Geemen math/0609839 (KS of RM Hodge structures).
  - Schlickewei 0907.2503 Thm 1: KS ~ B^{2^{d−1}}, with B controlled by a corestriction of C^+ over E (search
    snippet).
  - Y. Zhu 1906.10157 Thms 5.1–5.2: the corestriction "B_Cor" of the quaternion algebra C^0 of the ternary E-form; and
    every simple abelian fourfold with definite QM is the KS of a ρ = 16 K3 with quadratic RM.
  - Cite all three. Prop 2.1 is known.

**2. Prop 2.2: CORRECT. The proof can be shortened. The Witt-index phrasing was not found in the literature.**
- Shorter proof: Cor(Q) is central simple over Q inside C^+(T), and C^+(T) has centre K. So Cor(Q) ⊗_Q K → C^+(T) is
  injective (the source is simple) and onto by dimension (32 = 32). Hence C^+(T) ≅ M2(B0 ⊗ K) and
  [C^+(T)] = res_{K/Q}[B0]. The local analysis (index 1 ⇔ −d ∈ Q_p^{×2} and C(T_p) non-split) matches hk Lemma 3.1.
- p = 2 by reciprocity is legitimate. inv_2(B0) is the sum over all w | 2 of inv_w(Q), which is what reciprocity
  over E gives, also when 2 splits in E.
- Scripts reproduce:
  - 960 forms, 0 mismatches, 279 with an index-1 prime.
  - Q reciprocity 0/300; projection formula 0/1500.
  - Break: 320/320 fail.
- My extra runs:
  - D ∈ {17, 41, 14, 15, 19, 21, 33} (two places over 2 when D = 17, 41): 420 forms, 0 mismatches, 132 with an
    index-1 prime.
  - My own break (predict R ∩ non-split instead of R ∩ split): 180/180 mismatch. The test is not blind.
- Novelty: Zhu does not mention the centre K or the Witt index (checked). I found no statement of the form "index-1
  primes = R ∩ split(K)". Since it is a two-line consequence of Cor(Q) ⊗ K = C^+(T), call it folklore-level.

**3. Lemma 5.1 and the K3 realisation: CORRECT (elementary).**
- T_f has the same Hodge decomposition. q_f = tr(f·b_E) is still a polarisation: the eigenspaces V_{σi} are
  q_f-orthogonal and scaled by σi(f) > 0, so the signatures stay (2,1) and (0,3).
- MT is unchanged (SO(fb) = SO(b)). C^+ of a scaled ternary form is unchanged, so B0 is unchanged.
- disc = N(f)^3 d, so K_f = Q(√(−dN(f))). ✓
- (c) follows from the uniqueness of c with tr(c·b) = given form.
- (b): the local norm-class argument (split / inert / ramified) and weak approximation with total positivity are
  right.
- Example f = 3 − √2: N(f) = 7, and 7 is ramified in Q(√−119). ✓ (script: 357 of 612 twists are bad-free).
- T_f split ⇒ T_f ↪ U^3 ⊕ ⟨−a⟩ by hk Lemma 3.1, which the hk referee checked. So Thm K's hypothesis does hold for S_f.
- Realisation by a K3 surface:
  - Codimension 16 ≥ 3 gives a rational embedding into Λ_K3,Q with complement of signature (1,15).
  - Transport the Hodge structure and use surjectivity of the period map.
  - T_Q is an irreducible Hodge structure, so T(S_f)_Q = T_f. NS has signature (1,15), so S_f is projective. ✓
- "Same Shimura curve": same group and same domain. The arithmetic group differs, so it is the same curve up to
  commensurability/Hecke, which is harmless.

**4. Prop 5.2: CORRECT, but the hypothesis "Thm K" is superfluous (see headline).**
- Hom_Hdg(T, T_f) = End_Hdg(T) = E for the general member, so γ is automatically E-linear (E is commutative).
- ᵗγ is the q-adjoint: q(x, ᵗγ y) = q_f(γx, y), which gives ᵗγ = fg. ✓
- Splitting off the T-block is algebraic: NS projectors are algebraic, and Hom_Hdg(T, NS) = Hom_Hdg(NS, T_f) = 0.
- The author's composition argument is valid as written. It just does more than it needs to.
- "Never a similitude": CORRECT. γ is a similitude ⇔ f g^2 ∈ Q ⇒ N(f) ∈ Q^{×2} ⇒ K_f = K, which contradicts
  "T index-1, T_f split" by Prop 2.2. So Buskin/Huybrechts (Hodge isometries are algebraic) and compositions of
  similitudes cannot supply γ. ✓
- Converse: θ_√D algebraic does not give γ. So this is a sufficient condition only.

**5. Lemma 3.2 and "Markman does not touch the block": CORRECT, with one wording fix.**
- ∧^2(W1⊗W2) = S^2W1 ⊕ S^2W2 = ∧^+ ⊕ ∧^−, and √D = √D·(π_+ − π_−) = √D·(Hodge star). ✓
- The wedge sign is checked by script.
- Wording fix: with ι = (s1, s2), s_i ∈ S^2U, the operator ᵗι(Ξ ∪ ι(·)) is rational iff ⟨Ξ, s1^2 + s2^2⟩ = 0. That is
  a linear condition on Ξ in the 5-dimensional S^4U-part, and it is never identically satisfied: s1^2 + s2^2 has
  rank ≤ 2, so it cannot be a multiple of the rank-3 invariant quadric. So "a Weil class Ξ" should read "a suitable
  (generic) Hodge class Ξ in the S^4U-part". These classes are algebraic once HC(B) holds.
- The Q-span-of-orbit argument for HC(B) is fine: B0^1(Q) is Zariski dense in a form of SL2, and S^4U is irreducible.
- Markman: his theorem concerns Hodge classes on abelian fourfolds (and ≤ 5 in the survey). The missing class lives
  on S × B or S × S, and every known route to it passes through the KS link ι.
  - So "Markman's abelian theorem does not by itself give θ_√D" is right. It is an observation about known routes,
    not a theorem that no route exists.
- "KS algebraic ⇒ HC(S×S)" is known (Varesco; André-style functoriality). Lemma 3.2 is a second proof, as stated.

**6. Novelty.**

| Item | Verdict | Cite |
|---|---|---|
| Prop 2.1 | known | van Geemen 0609839; Schlickewei 0907.2503 Thm 1; Zhu 1906.10157 Thms 5.1–5.2 |
| Prop 2.2 | correct, folklore-level | the Witt-index form was not found; it is a 2-line consequence of C^+(T) ≅ Cor(Q) ⊗ K |
| Lemma 5.1 | correct, elementary | twisting the polarisation by totally positive f is standard in van Geemen's RM setting (from memory) |
| Prop 5.2 | correct, elementary | true without Thm K |
| Lemma 3.2 | correct | second proof of a known implication |

- None of these closes θ_√D. The open status of the hk example is unchanged.

## Recommendation on the ledger
Record Prop 5.2 as **unconditional and elementary**, not as a "new conditional reduction on Floccari–Fu Thm K":
> If an algebraic cycle on S × S_f induces a nonzero Hodge morphism T(S) → T(S_f), where T_f is a non-similar
> E-twist (N(f) ∉ Q^{×2}), then θ_√D is algebraic.

Mark it "sufficient condition, no evidence it is easier; folklore-level". Do not tag it as depending on 2607.07528.
Also file Prop 2.1 as known (with the three citations), Prop 2.2 as correct/folklore-level, and Lemma 5.1 as correct.
Fix the "Equivalently" sentence and the "published" wording in RESULT.
