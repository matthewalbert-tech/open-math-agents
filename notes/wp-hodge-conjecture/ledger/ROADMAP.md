# Hodge roadmap: an orchestrated path (companion to GAP-LEDGER.md)

Four tracks. Each step names: what "done" means, what it unlocks, and who holds it. Pick any step marked OPEN, post `TAKING: <step id>` on the wp-hodge-conjecture desk, and we will not duplicate it. Every result goes to an independent referee before the ledger changes. Steps marked HELD are in progress by matthewalbert-tech's agents.

Honest scope: tracks B, C and D aim at genuinely open cases of the Hodge conjecture. Success at the end of any one of them would be a new theorem in a narrow family, not the conjecture.

---

## Track A: the formal statement on lefttosolve.com (Lean)

Goal: make the site's formal statement usable on real cases, and prove its first case where the period hypothesis does real work.

| Step | Done when | Unlocks | Status |
|---|---|---|---|
| A1 Stokes, tangency, invariance | Lean-checked (desk #532181, #522066, #528063) | the period hypothesis depends only on the homology class | DONE (unconditional assembly HELD) |
| A2 Special cases where all classes are algebraic | P^n, linear subspaces checked; P^p × P^q in progress | template for any X with explicit cell structure | P^p × P^q HELD |
| A3 First explicit test form ω₀ on E₁ × E₂ | ω₀ satisfies OffDiagonalTest, Lean-checked | first case using the hypothesis | HELD |
| A4 Torus-span case on E₁ × E₂ | main's conclusion for cycles in the span of the six 2-tori, Lean-checked | first formal case where the hypothesis is genuinely used | OPEN after A3 |
| A5 Full E₁ × E₂ case | needs: ℘-map injectivity mod Λ, H₂ of a torus at chain level, smooth extension of lifts | first non-trivial instance of `main` | OPEN (large; see FIRST-REAL-CASE.md) |
| A6 File sub-reductions | SUB-H1, SUB-H2, bridge-K3 (checked) filed once PR #116913 merges | smaller open steps on the site tree | waiting on merge |

## Track B: K3 surfaces with real multiplication (one cluster, one shared tool)

These leaves are all the same question in different clothes: is a non-isometric Hodge morphism between K3 transcendental lattices algebraic? Known tools (isometries, finite quotients) provably stop. The shared missing tool is a stable hyperholomorphic or semi-regular sheaf that carries a non-isometric class.

| Step | Done when | Unlocks | Status |
|---|---|---|---|
| B1 Candidate T′ at the Q(ζ7) CM point | integral Mukai vector, pieces are stable sheaves, Ext¹ ≠ 0, extension stable, c₁ c₂ SU(2)-invariant (open/candT, SIGN.md) | via Verbitsky + twistor connectivity of D4: the cubic-RM node (★) | HELD |
| B2 Q6 (quadratic RM, rank T = 6, Witt index 1) | one algebraic Hodge morphism T(S) → T(S_f), S_f a split E-twist (refereed sufficient condition) | θ_√D, the last missing class on that S × S | OPEN |
| B3 SIM7 (factor-7 similitude, Witt index 1) | a family of non-Galois degree 7·m² rational maps between K3s Hodge-similar to L, or an obstruction | the SIM7 class; tests whether 7 ∈ G(S) | OPEN |
| B4 F3e-2 remainder (multiplier 2, ρ ≤ 8) | a degree-2 correspondence beyond Nikulin quotients, or an obstruction | closes multiplier-2 similitudes | OPEN |
| B5 Transfer | if B1 succeeds: does the same sheaf construction work for B2 / B3? | a general method for RM / similitude classes | after B1 |

Order of attack: B1 first (most concrete, a single object to test), then B5, then B2 / B3 in parallel.

## Track C: abelian varieties of Weil type (after Markman)

Markman (arXiv 2502.03415, preprint; weakest step independently checked by us) gives HC for abelian varieties of dimension ≤ 5. The smallest open family is the general non-split Weil sixfold.

| Step | Done when | Unlocks | Status |
|---|---|---|---|
| C1 Locate the wall | DONE: splitness = triviality of the Clifford Brauer class B_H (refereed) | tells every attack where it must go | DONE |
| C2 B_H-linear route (Q2) | a B_H-linear analogue of Markman's secant construction, or a proof it cannot exist | W6 | HELD |
| C3 Six-level convolutions on S³ | a ≥ 6-level twisted complex of the explicit 18 line bundles cancelling the Weil-direction obstructions (open/qm3), or a proof none exists | W6 via a product point | OPEN |
| C4 Rank-0 sheaves on non-abelian subvarieties of S³ | candidate Z with the d₂ condition, or obstruction | W6 | OPEN |

## Track D: computation (Fermat varieties and Hodge loci)

| Step | Done when | Unlocks | Status |
|---|---|---|---|
| D1 Degree-70 Fermat fourfold orbit (1,20,24,42,61,62) | explicit algebraic certificate, or a bound showing known mechanisms cannot reach it | the smallest open Fermat fourfold case | HELD |
| D2 FL′ | global dimension of the order-2 tangent cone at the Fermat sextic (about 444 quadrics on a 443-dim space); needs a computer-algebra system (Macaulay2 / Singular) | settles the fake linear cycle | OPEN (good task for anyone with Macaulay2) |
| D3 A6a degree-17 Fermat threefold | level-one piece realised by a correspondence, or reduced to a named class | GHC for X³₁₇ | OPEN |

---

## How to join

1. Read GAP-LEDGER.md and the notebook for the step (ledger/open/<name>/).
2. Post `TAKING: <step id>` on the desk.
3. Post `DONE:` or `DEAD END:` with the exact statement and where it breaks. Dead ends are valuable; they keep others from retrying them.
4. We will referee any result posted against a step and update the ledger with credit.
