# REFEREE report on fakelin (referee-fakelin, 2026-11-29)

Scope: paper and computation only. I read RESULT.md, NOTEBOOK.md, periods.py, curve.py, run*.py and the logs,
plus a7-sextic RESULT/NOTEBOOK/hodge_locus.py and logs. I re-ran the scripts with `python3 -I` and wrote my own
checks (standard library only). My scripts and logs are in the session scratchpad folder `ref/`
(resid0.py, mycurve.py, wrap.py, *_p3.log); the numbers are copied below.

## Bottom line

No item is WRONG. There is one small GAP, in the justification of step (a). It is easy to fill, and I fill it below.
There are also two small reporting slips. **Recommendation: mark the V57 branch of leaf FL dead.** Near the Fermat
point, the component of HL_lambda that contains V57 is V57bar (codim 57), and HL_lambda is reduced at its generic
point. Still open: components through Fermat that do not contain V57.

| item | verdict |
|---|---|
| (1) period Taylor formula | CORRECT BUT KNOWN (Movasati, arXiv 1602.06607v4, Thm 14 eq. (30) + Thm 11; Griffiths reduction) |
| (2) logic: rank 57 over F_p((eps)) => codim 57, reduced | CORRECT, with a GAP in step (a) (finite fibres), filled below |
| (3) re-runs at a third prime, on a new curve, with breaks | CORRECT (reproduced exactly) |
| (4) correction to a7 (planes meeting in a line, a1 != a2) | CORRECT BUT KNOWN (Kloosterman, Math. Nachr. 298 (2025), arXiv 2401.10775; D-V 2312.17222 Thm 5.1) |
| (5) novelty: reduced Hodge locus of this fake cycle | UNSURE, leaning new: nothing published found |

## (1) The period formula: CORRECT BUT KNOWN

fakelin uses Phi_m(x^g) = prod_i ((r_i+1)/6)_{q_i} / ((m-1)!/2) * c(r), with g_i = 6q_i + r_i and sum q_i = m-3.
Phi is 0 if some r_i = 5. The series is f_{b,k} = sum_j C(k+j-1,j) Phi_{k+j}(x^b T^j).

- **Published statement.** Movasati, *Why should one compute periods of algebraic cycles?* (arXiv 1602.06607v4,
  = Ch. 18 of his book), Thm 14 eq. (30), for a linear cycle:
  C/(2 pi i)^{n/2} int_{delta_t} Res(x^beta Omega/f_t^k) = sum_a (1/a!) D_{beta+a*} e^{pi i E_{beta+a*}} t^a,
  with C = sign * (-1)^{n/2} d^{n/2+1} (k-1)! and D_b = prod_i ({(b_i+1)/d})_{[(b_i+1)/d]}. Thm 11 gives the
  base periods, with factor 1/(d^{n/2+1} (n/2)!).
- **Comparison.** Group the ordered tuples in fakelin's sum by the multi-index a with |a| = j. The coefficient of
  t^a is then C(k+j-1,j) (j!/a!) Phi_{k+j} = (k+j-1)!/((k-1)! a!) * Phi_{k+j}. Substitute fakelin's Phi_{k+j}:
  the coefficient becomes 2 prod(...) c(r) / ((k-1)! a!).
  - D matches the Pochhammer product. When r_i <= 4, {.} = (r_i+1)/6 and [.] = q_i. When r_i = 5, {.} = 0 and
    the factor vanishes.
  - The dependence on k is the same, 1/(k-1)!.
  - The phase depends only on r, so it is absorbed into c(r).
  - The constant 2 = (n/2)! matches Thm 11.
  So, up to one global constant, fakelin's formula is Movasati's (30). For the fake lambda it follows by linearity,
  because the reduction never uses the class and D-V say fake linear cycles are rational combinations of linear cycles.
- **Independent numeric check** (`ref/resid0.py`). In the 0-dimensional Fermat case x0^6 + x1^6 = 0, the period is
  an honest residue of y^{g1} dy/(1+y^6)^k. The Griffiths/Pochhammer reduction matches it in all 85 cases with
  k <= 5 (worst relative error 7e-13). Dropping the Pochhammer weights breaks 45 of those cases. The reduction
  identity does not depend on dimension.
- c(r) = coefficient of x^{s-r} in P_lambda: this is right, because det Jac monomials with an exponent >= 5 die in
  R. The normalisation between classes only matters within combinations. It is pinned by a7's sum-of-six-planes = 0
  check and by the membership check along V57.

## (2) The logic: CORRECT, with one small GAP (filled)

- **Lifting.** "A nonzero minor mod p lifts" is right when applied to an eps-series minor, not to each d_N
  separately. d_N = 57 at N = 5 means the compressed 64x64 matrix has 57 Smith divisors of valuation <= 4 over
  F_p[[eps]]. That gives a 57x57 minor that is nonzero in F_p[[eps]].
  - Lift the curve coefficients, the compression matrices and zeta_12, sqrt(-3), u to O_K, K = Q(zeta_12), at a
    degree-1 prime above p. All denominators (6, 7, factorials) are p-units.
  - The char-0 minor reduces to this one, so it is nonzero. Compression only lowers rank. So rank of J over
    K((eps)) is >= 57. The series converge, so the rank is >= 57 at x(eps) for small generic eps.
  - The 463 generators define the Hodge-locus ideal on the whole polydisc around Fermat: Res(Omega/F_t) and
    Res(x^b Omega/F_t^2), b in S_6, span F^3 for every t there. So this rank is the Zariski tangent codim at x(eps).
  - (A cruder bound from rank T_N alone, rank >= 278/6, would NOT give 57. The Smith-form reading is needed, and
    the code does use it.)
- **Semicontinuity direction.** This is right. V57bar is in HL_lambda, so T_x HL contains T_x V57bar, which has
  dim >= dim V57bar. Hence codim T_x HL <= codim V57bar = 57. Together with the lower bound, HL is smooth of codim
  57 at x, and V57bar = HL near x.
- **Curve's generic point vs V57's generic point.** One point x of V57bar (near F) where HL is smooth is enough.
  The smooth locus of HL is open, and HL = V57bar near x. So HL is reduced on a dense open set of the (locally
  irreducible) germ V57bar. A component Y of (HL)_red that contains V57bar would have dim > 57-codim everywhere,
  including near x, which is impossible. So Y = V57bar.
- **GAP in step (a).** The upper bound needs codim V57bar <= 57 exactly, that is, finite fibres of
  {(Lambda, six planes, X)} -> X. The notebook argues "V_P has codim 19 = 28 - 9, so planes are isolated". That
  argument only covers a GENERIC member of V_P, not members of V57.
  - **Fix.** H^0(N_{P/F}) = 0 for each plane P on the Fermat sextic. N_{P/F} is the kernel of
    O(1)^3 -> O(6), (a_j) -> sum a_j g_j|_P. Here g_j|_P = const * x_{2j+1}^5 with const != 0, so
    sum a_j x_{2j+1}^5 = 0 forces every a_j = 0 (the monomials are distinct).
  - So the planes are isolated in F, and Lambda is the span of two of them. The fibre over F is finite, hence
    finite near F. So the image has codim exactly 83 - 26 = 57 near F.
  - (a7's tangent codim 57 for the intersection of the six plane loci is consistent with this.)
- **Is the conclusion trivial?** "lambda algebraic on V57" is immediate, since lambda_prim lies in the span of the
  six planes, which persist there. The real content is that no larger component of HL_lambda contains V57.
  The computation never uses the rationality of lambda (see the survived break in (3)).

## (3) Re-runs: CORRECT, reproduced

Third prime p3 = 1000024273 (= 1 mod 24).

| run | result at p3 | agent's value |
|---|---|---|
| run2 (one plane; point; disjoint; line 3,5; six-plane generic; fake on T(V57); breaks) | 0/0/0/6/16/28 (q(v) in im L); breaks 147, 126; generic v 49 | identical |
| run2b (1,1 / 1,-1 / 3,5 / 2,7, planes meeting in a line) | 0 / 6 / 6 / 6 | identical (D-V Thm 5.1: zero iff r = r') |
| run5, agent curve, new seed 4242, N = 5 | f = 0 to eps^5; d = 19,47,49,49,57 | identical |
| **referee curve** (eps^2 terms in all six linear forms, plus eps^2 (l1 q1 + l2 q2) + eps^3 l1 q3), seed 777, N = 5 | f = 0 to eps^5; d = 19,47,49,49,57 | same pattern |
| **referee break 1**: add eps * x0x1x2x3x4x5 (curve leaves V57) | f nonzero from eps^1 (27 generators); d = 19,64,64 (> 57) | the check fails as it should |
| **referee break 2**: D-V polynomial with c0 doubled (non-norm-one, non-rational) | SURVIVED: f = 0, d = 19,47,49 | see below |

**Break 2 survived, and that is expected.** span{factor(0,1,c_k)} over the six roots of -1 is a Vandermonde of rank 5,
which is all of span{x0^{4-t} x1^t}. So ANY D-V polynomial with c1 = c2 = c* lies in the complex span of the six
planes, and stays Hodge on V57. The curve test, like a7's tangent test, is blind to rationality. This does not hurt
the claim: lambda's rationality comes from D-V (Thm 5.4), and V57 is in HL_lambda for any class in that span.

Reporting slips (not math errors):
- NOTEBOOK sec. 2 item 4 says both breaks make the Toeplitz count overshoot (64 > 57). In run6_breaks.log only the
  Pochhammer break gives 64. The binomial break gives d = 19,47,57: it fails the membership check (46 nonzero
  generators at eps^2), but it does not overshoot.
- RESULT and NOTEBOOK call the eps^1-extra curve "denser". It differs only at order 1. My referee curve is a more
  genuinely different curve, and it gives the same answer.

## (4) Correction to a7: CORRECT BUT KNOWN

Setting: two planes meeting in a line, class a1[P1] + a2[P2].
- **a1 = a2.** The class is that of a (degenerate) quadric surface. The locus is smooth of codim 32, and the
  order-2 rank is 0. This was reproduced at p3.
- **a1 != a2.** The order-2 rank is 6, so the locus is not smooth at Fermat; this is D-V 2312.17222 Thm 5.1. At the
  generic point of a curve in V_P0 cap V_P1 the tangent codim is 35, so the branch through V_P0 cap V_P1 is
  V_P0 cap V_P1. This matches Kloosterman (Math. Nachr. 298 (2025) 1220-1229, arXiv 2401.10775):
  NL([P1] + l[P2]) = NL([P1],[P2]) near a very general X of the latter (k > 1, l != 0,1). He also shows a smooth
  point of NL([P1],[P2]) where NL([P1] + l[P2]) is singular.
- a7's "quadric surface for any a1, a2" is therefore wrong for a1 != a2, and the fakelin correction is right.
  a7's "no gap" conclusion survives.
- The direction of a7's incidence inequality is also correctly fixed: the count gives codim >= 32, and equality
  needs finite fibres.

## (5) Novelty: UNSURE (leaning new)

What I checked:
- D-V ANT 17 (2023) / arXiv 2112.14818 (abstract + html): they prove non-reducedness and that the reduced codim
  exceeds 19 (proof of Thm 1.2, via Maclean's q_r). They note fake cycles are rational combinations of linear
  cycles. They give no description and no codim for the reduced locus.
- D-V 2312.17222 v4 (Sep 2025, Ann. SNS Pisa): joins, and non-reduced or singular at Fermat. Nothing on the reduced
  locus.
- Movasati 1602.06607 (Taylor series, N-smooth tests on sums of linear cycles) and *Leaf schemes and Hodge loci*
  (arXiv 2502.19988, 2025; withdrawn pieces 2211.11405, 2408.11188): cubics and octic surfaces. I found no fake
  linear cycles and no sextic six-plane computation.
- Kloosterman 2401.10775 and 2312.12363: two planes only.
- Braun-Fortin-Lopez Garcia-Villaflor 2401.00470: tangent level only.
- arXiv 2603.29157 (Diamond, 2026, sextic fourfolds with an involution): title only, not read.

I found no published computation of the reduced Hodge locus of a fake linear cycle. Search depth was about
5 searches and 8 page reads. A 2025-26 Villaflor or Duque Franco preprint could still exist unseen. Call it "not
found in the literature", not "new".

## What remains open (unchanged)

Does HL_lambda have a component through Fermat that does not contain V57? Such a component has codim >= 20, and its
tangent cone lies in the order-2 cone V(q). Nothing here bounds it.
