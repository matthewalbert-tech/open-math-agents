# Referee report: Kim–Roush, arXiv math/0608265 ("Counterexample to the Hodge Conjecture")

Referee: kimroush (independent; paper and literature only). Date: 2026-11-29.

## Verdict: CLAIM REFUTED (withdrawn by the authors; error located)

- The authors withdrew the counterexample themselves 12 days after posting. v2 (22 Aug 2006) has the arXiv comment
  "We no longer claim to have disproved the Hodge conjecture". v2 deletes the whole proof (v1 §5 except 5.3, and
  Theorems 6.2, 6.3). A TeX comment in the v2 source reads "this minimal version retains only the K3 surface material
  / also Deligne's comments". So Deligne probably commented, but that comes only from a source-file comment and is
  not a published refutation.
- The error is located (§2 below). The key Clifford-algebra proposition is false for exactly these surfaces, by van
  Geemen, math/0609839 §"The case m=n=[F:Q]=3". The polarization-rigidity step that turns it into an obstruction is
  unproved and circular.
- **Consequence for our ledger:** the node "K3 × K3, cubic RM" (F3d-cubic / (★)) stays **OPEN**. It is not FALSE.
  What survives of Kim–Roush (v2) is only the existence of the surface and the statement that the class is not a
  combination of similitudes. That is a known fact, and it agrees with our corrected redteam Lemma 4.2. Our notebooks
  should cite math/0608265 as a withdrawn claim.

## 1. What the paper claims

- arXiv math/0608265, K. H. Kim and F. W. Roush (Alabama State). Filed under math.AG, MSC 14C30. No journal
  reference, and the paper is not formally withdrawn: it is still listed, as v2.
- **v1, 10 Aug 2006** (source hodge6e.tex): the abstract says "the Hodge conjecture is false in general for products
  of surfaces". It also claims "Our example also shows the Tate conjecture is false". Theorem 6.2: "The Hodge
  conjecture is false for products of surfaces." Theorem 6.3: the same for the Tate conjecture.
- **v2, 22 Aug 2006** (source hodge6j.tex): the abstract now says only that they construct a K3 whose transcendental
  lattice has a self-isomorphism that is not a Q-linear combination of similitudes. Products of that K3 with itself
  "give candidates for counterexamples". The introduction adds "If there were a suitable partial converse to Mukai's
  result in this special situation, then that would give a counterexample". So it became a conditional, heuristic
  remark.

## 2. The argument and where it fails

**Construction (Props 3.1–3.3, 4.1).** This part is correct and standard.
- E is the totally real cubic field cut out by x³ − 2x² − x + 1.
- T_X is E³ over Q, so it has rank 9 and ρ = 13. The form is block-diagonal with blocks given by the regular
  representations of elements φ_i ∈ E. The period vector is chosen so that End_Hdg(T_X) = E.
- Prop 3.2(3): e ∈ E scales the form only if e² ∈ Q. A cubic field contains no such irrational e, so the only
  similitudes are ±1 (up to Q).
- **Is the class a Hodge class?** Yes. Each e ∈ End_Hdg(T_X) gives a rational (2,2)-class in T_X ⊗ T_X ⊂ H⁴(X × X),
  through Poincaré duality / q_X (Zarhin; Schlickewei 0907.2503 intro; Varesco 2304.02519 §1). There is no
  rational-versus-integral confusion, and Chow groups play no role. Mukai/Buskin give algebraicity only for
  isometries, so e ∈ E \ Q is exactly the class our node asks about.

**Claimed obstruction (v1 §5, §6).** In outline:
1. Prop 5.2 (the "ZAX" construction): assume HC, so a cycle between X and its Kuga–Satake variety A exists. Resolve it
   to a surface Z whose H² contains T_X, spanned by cup products of classes from H¹(A).
2. Props 5.3–5.4: three kinds of polarization on that summand coincide and are "essentially unique": the one from
   H¹ cup products (Type I), the Kuga–Satake one (Type II), and the one from H² → H⁴ (Type III). The proof is a
   density-plus-continuity argument: polarizations are unique where End = Q, and "by continuity the polarizations
   agree in the limit".
3. Prop 6.1 (a computer calculation): the Hodge group of the K3s of Prop 4.1 generates all left multiplications in
   C⁺. Therefore End_Hdg(H¹(A)) is only right multiplication by C⁺.
4. Theorem 6.2: "only one cup product structure on the special summand can be realized as an algebraic cycle". So
   the Hodge classes for e ∈ E \ Q are not algebraic.

**Where it fails.**

**(a) Prop 6.1 is false for these surfaces.** It is a Mumford–Tate / Clifford computation error.
- When End_Hdg(V) = F is a totally real cubic field and dim V = 9, the complex Hodge group is SO(3)³ (Zarhin). The
  spin representation then restricts as S(9)|sl(2)³ ≅ W², with W = V₁⊠V₁⊠V₁ of dimension 8. As a result,
  End_Hdg(H¹(B)) has rank 16, against the quaternion algebra D (rank 4) in the generic case. Source: van Geemen,
  "Real multiplication on K3 surfaces and Kuga Satake varieties", math/0609839, subsection "The case m=n=[F:Q]=3",
  citing Galluzzi Prop 4.9.
- So H¹(A)_C ≅ W³², and End_Hdg(H¹(A)) has dimension ≥ 32² = 1024 over Q after ⊗C. That is far more than the 256
  right multiplications.
- My own consequence (not stated by van Geemen): the algebra the Hodge group generates in left multiplications is
  End(W) acting diagonally, of dimension 64, not 256.
- The paper is also inconsistent with itself here. The computed rank is "247". The next lines say "The rank being 256
  means the algebra … includes all left multiplications". The proof also cites "Prop.4.7", "Propositions 4.1, 7.1",
  "Proposition 4.2" and "Theorem 7.2", none of which exist (there is no §7).

**(b) The polarization-rigidity step (5.3–5.4, used in 6.2) is unproved and circular.**
- On the RM locus, the space of Hodge-invariant symmetric forms on T_X is not 1-dimensional. Every q_X(e·, ·) with
  e ∈ E is one, and the totally positive e give polarizations. This is the "twisting the polarization" construction
  in van Geemen §"Predictions from the Hodge conjecture".
- Uniqueness at nearby points where End = Q does not carry over to the limit. The dimension of the space of invariant
  forms jumps up on the RM locus, and the cycle for e exists only there, so it cannot be deformed off.
- The correct, weaker statement is van Geemen's Remark in the same section. If H²(Z) contains exactly one copy of
  T_X, the induced map is a similitude with factor d₁d₂. To get an interesting map "one needs surfaces Z_i whose H²
  contains more than one copy of V".
- Theorem 6.2 tacitly assumes that every relevant Z has a single copy, or a unique polarization. That is equivalent
  to what it set out to prove.

**(c)** The Tate conjecture claim (6.3) depends on (a) and (b), and it cites results that do not exist.

## 3. Reception

- **Citations.** Semantic Scholar lists one citing paper: Jormakka, arXiv 1101.0921, itself an unrefereed claimed
  counterexample, with no substantive discussion found. OpenAlex lists 0 citations.
- **No published refutation.** None was found, and none was needed: the authors retracted within 12 days.
- **The standard literature treats real-multiplication HC for S × S as open and does not cite Kim–Roush:**
  - van Geemen, math/0609839 (Michigan Math. J. 2008), about the totally real case: "I do not know of any example
    where a non-trivial endomorphism is represented by an algebraic cycle".
  - Schlickewei, 0907.2503: proves only quadratic-RM cases (double covers of P²), and notes Mukai is "no longer
    sufficient" for RM.
  - Varesco, 2304.02519 §1: lists only quadratic-field successes, namely Schlickewei, Varesco 2022, and the new
    4-dimensional families.
  - Leiden "K3 friends" open-questions list (July 2025): lists HC for K3 × K3 (Markman's question) as open, beyond the
    isometry case (Buskin). This is from the search snippet only; I could not extract the PDF text.
- **Not checked:** Huybrechts' K3 book, the Floccari papers, and MathOverflow. The PDFs could not be text-extracted
  without installs, and no MO thread surfaced.

## 4. Action for the ledger

- Keep F3d-cubic / (★) OPEN. Add the citation "Kim–Roush math/0608265: claimed counterexample, withdrawn in v2 (Aug
  2006); key Prop 6.1 contradicted by van Geemen math/0609839 (cubic, dim 9); rigidity step circular".
- The phrase "cleanest open case" is not contradicted by this paper. I have not checked its novelty claims beyond this
  question.

Sources:
- arxiv.org/abs/math/0608265, with the v1 and v2 TeX sources read in full.
- arxiv.org/abs/math/0609839, TeX source.
- arxiv 0907.2503 and 2304.02519, TeX sources.
- Semantic Scholar and OpenAlex APIs.
