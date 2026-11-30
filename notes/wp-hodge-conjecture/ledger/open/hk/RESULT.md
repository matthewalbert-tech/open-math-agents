# RESULT (hk): hyperkähler case

**New?** No open case is solved. I found three things that I could not find stated, all with full proofs in
NOTEBOOK.md:
1. A clean reduction: K3^[2]-type fourfolds with RM are equivalent to RM K3 squares.
2. An explicit lattice criterion for the cases the newest results miss.
3. Computed examples of those missed cases.
Each is probably close to folklore, and none is refereed.

**Frontier.**
- The smallest open projective HK case is a K3^[2]-type fourfold X, degree 4 (the (2,2)-classes).
- Kum2 is done: Floccari–Varesco, Math. Ann. 2025.
- The difficulty lies INSIDE the Verbitsky component, because H^*(K3^[2]) is the Verbitsky component. This is the
  opposite of Kummer type, where the Verbitsky component is fully algebraic.
- For K3^[2]-type, Hdg^4 = Sym^2 NS ⊕ {θ_e : e ∈ E self-adjoint}, where E = End_Hdg(T).
- Known: E = Q or CM (my Prop C, from Markman 2024 plus Charles–Markman). Also known: T_Q ↪ U^3 ⊕ ⟨−a⟩
  (Floccari–Fu, arXiv 2607.07528, Thm K, preprint), and the Schlickewei and Varesco RM families.
- Open: real multiplication (RM) outside those cases.
- Smallest open instance: rank T = 6, E = Q(√D), ρ = 17, with T_Q of Witt index 1 at some prime. One class is
  missing, θ_√D. It is primitive, orthogonal to every known algebraic class, and has ∫θ² = 12D.
- Explicit example: E = Q(√2), T_E = ⟨−5+4√2, −5+4√2, −6−√2⟩, bad prime 7.

**Coordinator's referee request (ledger L10 / A5).**
- L10 HOLDS: HC_4(S^[2]) ⇔ HC for the Z/2-invariant part of H^4(S×S). For RM S that is ⇔ HC(S×S), because the
  invariant Hodge classes are exactly the self-adjoint e, which is all of E.
- Correction to the ledger: non-Hilbert-scheme K3^[2]-type X with rank T ≤ 19 are NOT a separate open node. Markman's
  algebraic Hodge isometries make each one equivalent to S×S for a K3 surface S with the same T.
- Only rank T ∈ {20, 21, 22} can give genuinely non-K3 RM cases, e.g. Fano varieties of lines of RM cubic fourfolds.

**Attempts, and where each stops.**
- (a) Mumford–Tate / LLV analysis plus Kuga–Satake. It reduces everything to the one class θ_√D, and then needs the
  Kuga–Satake correspondence to be algebraic. In the index-1 case no Kummer or OG6 bridge can exist (lattice
  obstruction).
- (b) Lagrangian fibrations. They exist here, but a lemma (conditional) shows every relative correspondence acts on T
  by a scalar. Markman's modular sheaves give only isometries, and the only isometries in E are ±1.
- (c) Degeneration. θ_√D is algebraic on a dense countable set of special points of the RM curve, but density proves
  nothing. The step needed is a semiregular sheaf at a special point whose whole Chern character stays Hodge along
  the RM curve. No candidate is known.

**Sharpest open sub-question.** Is θ_√D algebraic on S^[2] (equivalently on S×S)? Here S is the general K3 surface in
a 1-dimensional family with RM by Q(√D) and rank T = 6, with T_Q non-split at some prime. Equivalently: is the
Kuga–Satake correspondence algebraic for S?

**Confidence.**
- High: the reductions (2.3–2.6) and Lemma 3.1.
- Medium: the frontier table. It rests on abstracts and fetched summaries; theorem numbers need checking before
  filing.
- Low-medium: Lemma F and the Clifford-algebra interpretation.
