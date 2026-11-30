# REFEREE (referee-a3) on open/a3-similitude/RESULT.md, NOTEBOOK.md, nikulin_test.py

Date 2026-11-29. Paper + literature + stdlib Python only. Independent check script: `referee_check.py` (run:
`python3 -I referee_check.py <dir containing nikulin_test.py>`).

## Headline

- **No WRONG items in the mathematics.** Theorem A (a), (b), (c), Lemma 1, Lemma 2, the symmetry and Prop B check out.
- **GAP in the proposed ledger edit, not in the proofs.** F3e in GAP-LEDGER.md covers every non-square multiplier λ.
  Theorem A only covers the class λ ∈ 2·Q*². The suggested replacement text ("ρ ≤ 8, or ρ ∈ {9,10} with the Hasse
  condition failing") drops that qualifier. Applied as written, it would wrongly shrink the range for λ = 3, 5, 6, ...
- Minor fixes: the failing example also fails at p = 2 (the product formula forces failures in pairs), not only at
  p = 5. "92%" is a statistic of the script's ad-hoc sampling, not a density. Some citation locators are off or
  unverified (below).

**Recommendation: APPLY WITH MODIFICATION.** Split F3e. New leaf F3e-2 (λ ∈ 2·Q*², End = Q): OPEN only for ρ ≤ 8, or
ρ ∈ {9,10} with the Theorem A condition failing; known for ρ ≥ 11, and for ρ = 9, 10 under the Hasse condition (team
result, refereed once here; (a) is likely folklore). F3e for other non-square λ stays as it is. Record Prop B as an
obstruction to a named toolkit only. It is not evidence against the Hodge conjecture.

## Item 1. Theorem A

**(i) Criterion and local conditions: CORRECT.**
- Varesco, arXiv 2304.02519, Prop 2.5 (checked on ar5iv): "X is Hodge isometric to a K3 surface admitting a Nikulin
  involution iff T(X)_Q embeds in (U³ ⊕ E8(−2))_Q". Lemma 2's Witt-cancellation translation is right. E8(−2)_Q ≅
  ⟨−1⟩⁸ because ⟨2,2⟩ ≅ ⟨1,1⟩, so Λ_Q = W ⊕ ⟨−1⟩⁸. Cancellation in both directions is valid over a field.
- I recomputed the local conditions:
  - ρ ≥ 11: the codimension ρ − 8 is at least 3. So representation is automatic over Q_p (O'Meara 63:21), and over R
    (1, ρ−1) ⊇ (0, 8) holds. Hasse principle for representations: O'Meara 66:3.
  - ρ = 9: C = ⟨d(N)⟩ and s(C ⊕ ⟨−1⟩⁸) = (d,−1)⁸(−1,−1)²⁸ = 1. So the condition is s_p(N) = 1 at all p.
    s_∞ = (−1,−1)²⁸ = 1 is automatic.
  - ρ = 10: C is binary with d(C) = δ < 0. s(C) = s(N) because d(⟨−1⟩⁸) = 1. A binary form ⟨a, aδ⟩ has s = (a, −δ),
    so it exists iff s_v(N) = 1 wherever −δ ∈ Q_v*², with the product formula and s_∞ = (−1,−1)³⁶ = 1 automatic.
- Independent check: I wrote a separate algorithm, `referee_check.py`. It greedily splits off ⟨−1⟩ eight times at
  each place, using Serre, *Course in Arithmetic* IV.2.2 Thm 6 + Cor. It matched nikulin_ok on 12,000 random
  diagonal lattices of rank 9–12, with 0 mismatches.
- The check is not blind:
  - My first draft had a bug in the n = 4 case and gave many mismatches.
  - A deliberate break (the ρ = 10 condition replaced by "s_p = 1 at all p") gave 1,594 mismatches.
- Citation nit: "Serre III.2 Thm 4" is not the right locator. The existence of forms with given invariants is Serre
  Ch. IV §2.3 Prop 6 (local) and §3.3 Prop 7 (global). The referee did not open Serre to confirm these numbers.

**(ii) "Nikulin involution iff E8(−2) primitive in NS": CORRECT BUT KNOWN. The rational-to-integral step is CORRECT.**
- Exact statements found:
  - Camere–Garbagnati, arXiv 1905.08859, Prop 4.4(a): a K3 X admits a symplectic involution iff E8(−2) is
    primitively embedded in NS(X). Prop 4.4(b): then ρ ≥ 9.
  - van Geemen–Sarti, math/0602015: §1.3 gives H²(X,Z)^ι ≅ U³ ⊕ E8(−2) and (H²)^ι⊥ ≅ E8(−2), both primitive. §2.1 gives
    the forward direction, ρ ≥ 9, and moduli dimension 11.
  - Morrison is cited there for the action ("[Mo, proof of Theorem 5.7]"). Morrison's original was not opened, so
    the notebook's attributions to Morrison are still unverified.
- The integral realisation (NOTEBOOK Lemma 2 note) is sound:
  - L = T_Q ∩ (U³ ⊕ E8(−2)) ⊂ Λ is primitive.
  - The transported period ω lies in L_C, with ω² = 0 and ωω̄ > 0. Surjectivity of the period map gives a K3 X.
  - T(X)_Q = L_Q, because T(S)_Q is the smallest rational subspace carrying ω.
  - NS(X) = L^⊥ contains the anti-invariant E8(−2) primitively, and has signature (1, ρ−1), so X is projective.
  - Prop 4.4(a) then gives the Nikulin involution.
  - T(S)_Q ≅ T(X)_Q extends to H² because N ≅ NS(X)_Q by Witt cancellation. Buskin applies.
  - This is also what Varesco's Prop 2.5 proves.

**(iii) Multiplier of the quotient: CORRECT.**
- van Geemen–Sarti §1.6 has π*b·π*c = 2(b·c), and §2.4 says T_X,Q ≅ T_Y,Q as rational Hodge structures (via the
  quotient).
- π_* on ι-invariant classes has π_*x·π_*y = 2x·y, and ranks agree. So T(Y)_Q ≅ T(X)_Q(2).
- The direction is immaterial modulo squares: T(1/2) ≅ T(2).
- Integrally, only T_X(2) ↪ T_Y is claimed in the literature (vGS §4.4 has equality for Morrison–Nikulin involutions).
  The proof only needs the rational statement.

**(iv) Composition: CORRECT.**
- With End = Q, Hom_HS(T, T') = Q·φ, and the Hodge automorphisms of T are ±1. So b∘ψ∘a = cφ with c ∈ Q*.
- The T ⊗ T' Künneth part of the algebraic correspondence is algebraic:
  - Künneth projectors are algebraic on surfaces.
  - N ⊗ N' is algebraic.
  - The mixed pieces N ⊗ T' and T ⊗ N' carry no Hodge classes, because T, T' have no rational (1,1) classes.
- The case S' ~ X (via π*) is also right, though by symmetry it is never needed.

## Item 2. Symmetry and the 7,386-lattice test

- **Symmetry: CORRECT** (easy). W(c) ≅ W for every c > 0, since H(c) ≅ H and ⟨−c⟩⁸ has d = 1 and s = 1. So T embeds in
  W iff T(2) does.
- **The script: re-run, output reproduced.**
  - ρ = 9: 3,309 (0,0) and 311 (1,1).
  - ρ = 10: 1,571 (0,0) and 2,195 (1,1).
  - Total 7,386 lattices, never mixed.
- What it actually tests: it builds N's rational invariants, takes the complement T in Λ_Q, scales it to T(2), and
  takes the complement N'. It then applies the same encoded criterion to N and N'. So it checks the symmetry and the
  invariant bookkeeping (complement and scaling formulas, which I re-derived). It does **not** independently test
  Lemma 2 or the criterion itself; `referee_check.py` does that.
- Break test: with the ρ = 10 criterion deliberately broken, the script shows 225 + 256 mixed pairs. So the symmetry
  check is not blind.
- The 92% / 42% failure rates depend on the sampling distribution. Do not call ρ = 9 failure "generic" without a
  real density argument.

## Item 3. Proposition B

- **Group facts: CORRECT BUT KNOWN.**
  - Coinvariant ranks for prime order p are 8, 12, 16, 18 for p = 2, 3, 5, 7. This follows from Nikulin 1979 (the
    trace formula with 24/(p+1) fixed points), Garbagnati–Sarti math/0603742, Hashimoto 2012 (Nagoya Math. J.;
    arXiv 1012.2682), and Camere–Garbagnati Cor 2.11 (Ω₂ = E8(−2), rank 8).
  - The ranks 12 for (Z/2)² and 14 for Z/4 are from the referee's memory, not re-fetched.
  - So rank 8 occurs only for Z/2, and every other group has rank ≥ 12 and needs ρ ≥ 13.
  - Symplectic G acts trivially on T, so the coinvariant lattice lies in NS and is negative definite.
- **Proof: CORRECT, as stated (named toolkit only).**
  - Every step multiplies the class of T by 1 (isometries, moduli of sheaves) or by 2 (Z/2 quotients).
  - The X/H → X/G case is handled correctly. When ρ ≤ 10, G = Z/2 and H = 1.
  - In the ρ ∈ {9,10} case, X has T(X) ≅ T(S)(c) inside W, and W(1/c) ≅ W, so the criterion would hold for S.
  - A degree-2 dominant rational map is Galois; a birational involution of a K3 is biregular; the quotient is K3
    only if the involution is symplectic.
  - Caveat: as the notebook says, this rules out a toolkit, not cycles.
- **Failing example: CORRECT.**
  - N = ⟨2,−2,−2,−4,−4,−4,−4,−6,−10⟩ ≅ ⟨2,−6,−10⟩ ⊕ ⟨−1⟩⁶ rationally.
  - s_5(⟨2,−6,−10⟩) = (2,−10)_5 = (2/5) = −1, while ⟨30,−1,−1⟩ has s_5 = 1.
  - The full invariants are s_2 = s_5 = −1 and s_3 = s_∞ = 1. So **it fails at p = 2 as well as at p = 5**; the
    text should say both.
  - Existence of S with this NS and End = Q: Morrison's ρ ≤ 10 realisation result (cited as Cor 2.9; numbering
    unverified) plus a very general member. Existence of S': T(2) has codimension 9 in Λ_Q, so the rational embedding
    exists, and the period map realises it.

## Item 4. Novelty

- **(a) ρ ≥ 11:** not found stated. Searched Varesco 2304.02519 (full ar5iv text, both halves) and 2203.09778
  (abstract), Camere–Garbagnati 1905.08859, van Geemen–Sarti, Huybrechts 1705.04063, Buskin, and web searches.
  - Varesco only notes the necessary bound rank T ≤ 13 and treats S = S' with RM (Thm 2.1).
  - It is a three-line corollary of Varesco Prop 2.5 plus O'Meara 63:21 plus Buskin; Mukai's ρ ≥ 11 isometry theorem
    would also suffice instead of Buskin.
  - Verdict: CORRECT; probably folklore. Label it "not found in the literature", not "new".
- **(b), (c), symmetry, explicit failures:** not found.
  - Closest related work: Camere–Garbagnati 1905.08859. Prop 4.4(d) and Thm 4.6 classify NS at ρ = 9 for K3s with
    involutions (L_{d,2}, L'_{d,2}), and Cor 4.7–4.8 cover 2^n:1 isogeny chains at ρ = 9.
  - That is integral, not rational, and contains no Hodge-conjecture statement. **Cite it** next to (c).
  - Schlickewei (self-products, RM) and Floccari (KS for ρ = 16 families) do not cover E = Q, S ≠ S'.

## Not refereed

The NOTEBOOK §4 "OPEN-BUT-REDUCES-TO GV" reduction (Noether–Lefschetz density reference marked unverified) was not
checked. Do not import it into the ledger on the strength of this report.

## Verdict table

| item | verdict |
|---|---|
| 1(i) criterion, local conditions ρ = 9, 10, ≥ 11 | CORRECT (fix Serre locator) |
| 1(ii) Nikulin iff E8(−2) ⊂ NS; rational → integral | CORRECT BUT KNOWN (Camere–Garbagnati Prop 4.4(a); vGS §1.3, §2.1; Varesco Prop 2.5); Morrison numbering unverified |
| 1(iii) T(Y)_Q ≅ T(X)_Q(2) | CORRECT (vGS §1.6, §2.4) |
| 1(iv) composition with Buskin | CORRECT |
| 2 symmetry; script | CORRECT; the script tests symmetry and bookkeeping, not the criterion; not blind (break caught) |
| 3 Prop B group facts; proof; example | CORRECT BUT KNOWN; CORRECT (toolkit only); CORRECT, but it also fails at p = 2 |
| 4 novelty | (a) not found, likely folklore; (b), (c) not found; cite Camere–Garbagnati |
| ledger edit as written | GAP: it must be restricted to multiplier class 2 |

Sources: arxiv.org/abs/2304.02519 (ar5iv); ar5iv math/0602015; arxiv.org/abs/1905.08859 (ar5iv); arxiv.org/abs/1012.2682;
arxiv.org/abs/math/0603742; arxiv.org/abs/1705.04063.
