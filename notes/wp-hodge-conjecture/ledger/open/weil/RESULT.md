# RESULT (weil)

**Nothing new on an open case. No open case of the Hodge conjecture is proved here.** What I did: confirmed
the frontier, named the smallest open instance, and proved three small lemmas that constrain the attacks.
I believe the lemmas are folklore, but I could not find them in print.

## Frontier (verified from abstracts / survey HTML)
- Markman, arXiv 2502.03415 v2 (Jun 2025, preprint): Weil classes are algebraic on split Weil sixfolds (all
  K). Via Schoen's product step this gives all Weil fourfolds, and so HC for abelian fourfolds.
- Markman's ICM survey arXiv 2509.23403, Cor. 1.3: **HC for all abelian varieties of dimension <= 5**
  (combining his result with Moonen-Zarhin, Tankeev and Ramon-Mari). Its open Question 11.4 is not used in
  the proof.
- Independent second proofs exist only for discriminant-1 fourfolds (Floccari-Fu, JMPA 2026;
  van Geemen-Rapagnetta preprint). **Least-verified link: fourfolds of discriminant != 1, and the dim-5
  cases that use them, rest on Markman's 96-page preprint alone.**
- **Smallest open case: dimension 6, the general non-split Weil sixfold.** Concrete instance: K = Q(i),
  H = diag(1,1,1,-1,-1,-3). It is non-split because 3 is not a sum of two squares; the family has 9 moduli.
  Koike's and Schoen's sixfold families are split (my sign check), so they do not reach it.
- Why not "exceptional classes not of Weil type": dimension 5 has none (Moonen-Zarhin 1999). The first ones
  I could verify live on X x X for a Mumford fourfold X, i.e. dimension 8. Whether a sixfold carries
  non-Weil exceptional classes I did not settle.

## Lemmas (proofs in NOTEBOOK.md)
- **Computation (`invariants.py`, break-tested):** a very general non-split sixfold has Hodge classes
  Q[theta] plus HW, with HW 2-dimensional in H^6 and orthogonal to all divisor products. A product point
  A4 x S2 has 11 Hodge classes in H^6 instead of 3.
- **Lift (Idea 1):** non-split sixfolds would follow from split eightfolds (multiply by a Weil surface), and 8
  is the least dimension this trick can reach. This trades one open case for another, so it is not progress.
- **Special loci (Idea 2):** every non-split component contains 5-, 4- and 3-dimensional product loci
  (A4 x S2, X3 x Y3, S^3) where HW is algebraic. The X3 x Y3 case is my composition argument through CM
  elliptic curves, using Markman's fourfold theorem. Hecke translates of these loci are dense, but density is
  useless: the missing step is exactly the variational HC.
- **Box-product obstruction (Lemma B):** no sheaf F ⊠ G at a product point has a Chern character that stays
  Hodge with a non-zero Weil part. I checked by hand that it fails at first order in the directions normal
  to the product locus. So a semi-regular object has to mix the two factors, as Markman's secant sheaves do.
- **Parity criterion (Lemma P, Idea 3):** suppose K has exactly one ramified prime. Then a polarized Weil
  sixfold with O_K-action is split if and only if every inert prime appears to an even power in the product
  of its polarization type d1...d6. In particular every principally polarized one is split. Families with
  principal or 2-power polarizations, such as Prym-type ones, therefore never reach a non-split component.

## Sharpest open sub-question
Take a point of the non-split component for K = Q(i), H = diag(1,1,1,-1,-1,-3), for example a product
A4 x S2 or X3 x Y3. Find a coherent sheaf or perfect complex E there with:
- ch(E) in Q[theta] + HW, with a non-zero HW part;
- E semi-regular, meaning its semi-regularity map is injective (Markman's weaker Q11.4 form would also do).
Lemma B rules out box products. Equivalently, find a 9-parameter family of varieties whose H^odd yields that
component; by Lemma P its polarization type must carry an inert prime to an odd power.

## Confidence
- Frontier facts: high. They come from abstracts and the survey text; I did not audit Markman.
- Lemmas: medium-high. Weakest steps:
  - Lemma P's local step at an inert 2.
  - Lemma D(b) assumes Markman's theorem covers non-simple fourfolds X x E (his abstract says "all").
- Novelty of the lemmas: low. They are probably known.
