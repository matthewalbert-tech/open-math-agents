# RESULT.md (redteam): counterexample hunt for the rational Hodge conjecture

**Headline: no counterexample, and no new theorem.** The hunt produced three clean statements and one precise
configuration that no known constraint rules out.

1. **Every known integral counterexample dies over Q for the same reason.** Atiyah–Hirzebruch (1962), Totaro
   (1997), Kollár (1992), Benoist–Ottem (2020; torsion per the abstract) and Engel–de Gaay Fortman–Schreieder
   (unverified) all produce torsion elements of Hdg/Alg, either torsion classes or a class α with Nα algebraic.
   Topological obstructions vanish rationally (Chern character, Thom). Degeneration invariants are Z/p-valued.
   A rational counterexample needs a Q-valued invariant that separates Hodge from algebraic. None is known.
   **That missing invariant is the obstruction to any disproof.**
2. **Voisin's Kähler counterexample (2002) is a positivity argument.** On sheaves, ∫ c_2 ω^2 ≥ 0, and the Weil
   classes sit on the boundary. It needs NS = 0. With an ample bundle you can twist, so the cone spans and the
   argument collapses. On a projective variety, positivity alone cannot give a rational counterexample.
3. **The textbook candidate is gone.** Markman (arXiv 2502.03415, 2025) proves Weil classes algebraic on all
   abelian fourfolds of Weil type, so HC holds for abelian fourfolds; his ICM survey (arXiv 2509.23403) says
   dimension ≤ 5 follows. These are preprints, refereeing status unknown.

**Proved here (each checked twice; inputs from memory are marked in NOTEBOOK §4):**
- Lemma 4.1: if S is a K3 with CM, every Hodge class of S×S is algebraic. Proof: norm-one elements of a CM field
  span it over Q, and each one is a Hodge isometry, algebraic by Buskin. Probably folklore.
- Lemma 4.2: for real multiplication (RM) by E of degree ≥ 3, the Hodge isometries and similarities of T span at
  most a quadratic subfield. So Buskin's and Varesco's tools cannot reach cubic RM.
- Prop 4.3: in any RM family M of K3 surfaces, the RM class on S×S is algebraic at every CM point (a dense set).
  So HC for the whole RM family ⇐ the variational Hodge conjecture for that flat class.

**Sharpest open sub-question isolated (a natural OC22 instance).** Take S a K3 with RM by a totally real cubic
field E, rank T(S) = 9, Picard number 13, in a 1-dimensional family. Is the RM (2,2)-class on the fourfold S×S
algebraic? It is orthogonal to every product of divisors, absolute Hodge, motivated, and algebraic on a dense
set of fibres. A counterexample here would also refute variational HC. No known constraint (CDK/BKT/BKU Hodge
loci, Deligne absolute Hodge, André motivated) rules it out. A proof would need to deform a cycle from a CM point
along the Shimura curve (Bloch semiregularity), the way Markman did for Weil classes. "Open" rests on a limited
search: likely, not certain.

**Confidence.** High on 1–3 and the lemmas. Medium that the cubic RM S×S case is open. Low on the speculative
Kuga–Satake link to Mumford fourfolds (NOTEBOOK §4). The belief that the rational conjecture could be false
gains no support from anything I found.

Sources: arXiv 2502.03415, 2509.23403 (Markman); 1802.01845 (Benoist–Ottem); 2304.02519 (Varesco);
2401.04072 (Bayer-Fluckiger–van Geemen–Schütt); math/0609839 (van Geemen); 0907.2503 (Schlickewei).
