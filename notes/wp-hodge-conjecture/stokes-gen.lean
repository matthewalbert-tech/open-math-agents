import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Notation.Indicator
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# The rational Hodge conjecture

Source: https://en.wikipedia.org/wiki/Hodge_conjecture
Credit: @Hennyrick

We use the equivalent homological statement for a connected smooth projective
complex variety. The geometry, tangent-space type test, periods and supports
are defined below. No choice of cohomology theory or cycle-class map occurs
in the hypotheses. Every smooth projective variety admits a projective embedding.

For the type and periods, see P. Deligne, The Hodge Conjecture, pp. 45–46.
For the top homology of an algebraic support, see V. Ginzburg, Geometric
methods in the representation theory of Hecke algebras and quantum groups,
Proposition 1.1 (arXiv:math/9802004).
-/

namespace OMA.S_wp_hodge_conjecture

open MeasureTheory
open scoped BigOperators

/-- The ambient complex matrix space. The projective point of a nonzero homogeneous
vector is the Hermitian orthogonal projector onto the complex line that it spans. -/
abbrev HSpace (n : ℕ) := (Fin (n + 1) × Fin (n + 1)) → ℂ

noncomputable def projPt {n : ℕ} (z : Fin (n + 1) → ℂ) : HSpace n :=
  fun ij => z ij.1 * star (z ij.2) / (∑ j, z j * star (z j))

/-- A projective algebraic set is the common zero locus of homogeneous polynomials.
The vector 0 does not represent a point of projective space. -/
def ProjAlg (n : ℕ) (X : Set (HSpace n)) : Prop :=
  ∃ equations : Set (MvPolynomial (Fin (n + 1)) ℂ),
    (∀ f ∈ equations, ∃ e : ℕ, f.IsHomogeneous e) ∧
    ∀ x, x ∈ X ↔ ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ f ∈ equations, MvPolynomial.eval z f = 0

/-- A projective algebraic set has complex dimension at most k precisely when
some k+1 hyperplanes have no common point on it (projective dimension theorem
and generic hyperplane sections). This includes empty supports. -/
def SmallSupport (n k : ℕ) (Y : Set (HSpace n)) : Prop :=
  ProjAlg n Y ∧
  ∃ L : Fin (k + 1) → Fin (n + 1) → ℂ,
    ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ j, (∑ i, L j i * z i) ≠ 0

abbrev HChartSpace (d : ℕ) := Fin d → ℂ

/-- Holomorphic homogeneous coordinates on an open subset of complex affine space. -/
def HolLiftInto {n d : ℕ} (X : Set (HSpace n)) (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ g U ∧
    ∀ u ∈ U, g u ≠ 0 ∧ projPt (g u) ∈ X

/-- A chart is a complex immersion inducing a homeomorphism onto an open subset of X.
The inverse only needs to be continuous on that subset. Local lifts of genuine charts
exist by normalising one nonzero homogeneous coordinate. The rank and topology
conditions preclude singular or multiply covered parametrisations. -/
def SmoothProj (n d : ℕ) (X : Set (HSpace n)) : Prop :=
  ProjAlg n X ∧ IsConnected X ∧ ∀ x ∈ X,
    ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d),
      HolLiftInto X U g ∧ IsOpen V ∧ x ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

abbrev AmbientForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :=
  E → E [⋀^Fin m]→L[ℝ] ℂ

/-- Differential forms on a closed embedded manifold extend smoothly to the ambient
space. Closedness is imposed only on tangent vectors. A form of total degree 2k
has type (a,b) exactly when rotation of all its tangent arguments by z on the unit
circle multiplies its value by z^a times the conjugate of z to the power b.
Holomorphic lifts are enough to test both conditions, since they include local charts. -/
def OffDiagonalTest {n : ℕ} (X : Set (HSpace n)) (d k : ℕ)
    (ω : AmbientForm (HSpace n) (2 * k)) : Prop :=
  (∀ r : ℕ, ContDiff ℝ r ω) ∧
  ∃ a b : ℕ, a + b = 2 * k ∧ a ≠ b ∧
    ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)),
      HolLiftInto X U g → ∀ u ∈ U,
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f u
        (∀ v : Fin (2 * k + 1) → HChartSpace d,
          extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
        ∀ (z : ℂ), ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace d,
          ω (f u) (fun j => D (z • v j)) =
            (z ^ a * (star z) ^ b) * ω (f u) (fun j => D (v j))

-- The affine integration coordinates omit barycentric coordinate zero.
abbrev Param (k : ℕ) := Fin k → ℝ

def stdSimplex (k : ℕ) : Set (Param k) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}

abbrev BarySimplex (k : ℕ) := ↥(_root_.stdSimplex ℝ (Fin (k + 1)))

abbrev Simplex (k : ℕ) (E : Type*) [TopologicalSpace E] := C(BarySimplex k, E)

abbrev Chain (k : ℕ) (E : Type*) [TopologicalSpace E] := Simplex k E →₀ ℚ

def ChainIn {k : ℕ} {E : Type*} [TopologicalSpace E] (X : Set E) (c : Chain k E) : Prop :=
  ∀ s, c s ≠ 0 → ∀ t, s t ∈ X

-- Push barycentric weights along the unique order-preserving injection skipping i.
noncomputable def simplexFace {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (i : Fin (k + 2)) : Simplex k E :=
  s.comp ⟨_root_.stdSimplex.map i.succAbove, _root_.stdSimplex.continuous_map i.succAbove⟩

noncomputable def boundary (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain (k + 1) E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun s =>
    ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))

def IsCycle {E : Type*} [TopologicalSpace E] {k : ℕ} (c : Chain k E) : Prop :=
  match k, c with
  | 0, _ => True
  | j + 1, a => boundary j a = 0

def IsSmoothSimplex {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex k E) : Prop :=
  ∃ g : Param k → E, (∀ r : ℕ, ContDiff ℝ r g) ∧
    ∀ t : BarySimplex k, g (fun i => t.val i.succ) = s t

def IsSmoothChain {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Chain k E) : Prop :=
  ∀ s, c s ≠ 0 → IsSmoothSimplex s

noncomputable def simplexExtension {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex k E) : Param k → E := by
  classical
  exact if h : IsSmoothSimplex s then Classical.choose h else fun _ => 0

-- Affine coordinates t_i are the barycentric coordinates at vertices 1,...,j.
-- The tangent vectors below are the oriented coordinate basis of the simplex.
noncomputable def simplexPeriod {n j : ℕ} (ω : AmbientForm (HSpace n) j)
    (s : Simplex j (HSpace n)) : ℂ :=
  let g := simplexExtension s
  ∫ t in stdSimplex j, ω (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ)))

noncomputable def period {n j : ℕ} (ω : AmbientForm (HSpace n) j)
    (c : Chain j (HSpace n)) : ℂ :=
  c.sum fun s q => (q : ℂ) * simplexPeriod ω s

section ChainBits
variable {E : Type*} [TopologicalSpace E]
theorem boundary_single {k : ℕ} (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
  simp only [boundary, Finsupp.linearCombination_single]


end ChainBits

section PeriodAPI

theorem period_zero {n j : ℕ} (ω : AmbientForm (HSpace n) j) :
    period ω (0 : Chain j (HSpace n)) = 0 := by
  simp [period]

theorem period_add {n j : ℕ} (ω : AmbientForm (HSpace n) j) (c d : Chain j (HSpace n)) :
    period ω (c + d) = period ω c + period ω d := by
  unfold period
  apply Finsupp.sum_add_index'
  · intro s
    simp
  · intro s q₁ q₂
    push_cast
    ring

theorem period_single {n j : ℕ} (ω : AmbientForm (HSpace n) j) (s : Simplex j (HSpace n))
    (q : ℚ) : period ω (Finsupp.single s q) = (q : ℂ) * simplexPeriod ω s := by
  unfold period
  exact Finsupp.sum_single_index (by simp)

theorem period_smul {n j : ℕ} (ω : AmbientForm (HSpace n) j) (q : ℚ) (c : Chain j (HSpace n)) :
    period ω (q • c) = (q : ℂ) * period ω c := by
  induction c using Finsupp.induction_linear with
  | zero => rw [smul_zero, period_zero, mul_zero]
  | add f g hf hg => rw [smul_add, period_add, period_add, hf, hg, mul_add]
  | single s r =>
    rw [Finsupp.smul_single, period_single, period_single, smul_eq_mul]
    push_cast
    ring

theorem period_neg {n j : ℕ} (ω : AmbientForm (HSpace n) j) (c : Chain j (HSpace n)) :
    period ω (-c) = -period ω c := by
  have h := period_add ω c (-c)
  rw [add_neg_cancel, period_zero] at h
  linear_combination -h

theorem period_sub {n j : ℕ} (ω : AmbientForm (HSpace n) j) (c d : Chain j (HSpace n)) :
    period ω (c - d) = period ω c - period ω d := by
  rw [sub_eq_add_neg, period_add, period_neg, sub_eq_add_neg]

end PeriodAPI

theorem period_finsum {n j : ℕ} (ω : AmbientForm (HSpace n) j) {ι : Type*} (S : Finset ι)
    (f : ι → Chain j (HSpace n)) : period ω (∑ i ∈ S, f i) = ∑ i ∈ S, period ω (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [period_zero]
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, period_add, ih]

theorem simplexExtension_spec {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Simplex k E} (hs : IsSmoothSimplex s) :
    (∀ r : ℕ, ContDiff ℝ r (simplexExtension s)) ∧
      ∀ t : BarySimplex k, simplexExtension s (fun i => t.val i.succ) = s t := by
  have hext : simplexExtension s = Classical.choose hs := by
    unfold simplexExtension
    exact dif_pos hs
  rw [hext]
  exact Classical.choose_spec hs


/-! (Copied verbatim from stokes-param.lean, owner hodge-stokes-param, CHECKED there.) -/
/-! ## Stokes on the PARAMETER simplex, all degrees (hodge-stokes-param).

Conventions (read off `simplexFace` / `IsSmoothSimplex` above; see STOKES-PARAM-NOTES.md):
* affine coordinates of a barycentric point `T` of a (k+1)-simplex: `u j = T j.succ`, `j : Fin (k+1)`;
* face 0 (skip vertex 0) is the slanted face: `v ↦ ins 0 (1 - ∑ v) v`, i.e. `(1 - ∑ v, v_0, …, v_{k-1})`;
* face `p.succ` is `u_p = 0`: `v ↦ ins p 0 v`;
* `ins p x w = Fin.insertNth p x w` inserts the value `x` at coordinate `p`.
No Jacobian factor appears with these parametrisations. -/

section StokesParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Insert the value `x` at coordinate `p`. -/
def ins {n : ℕ} (p : Fin (n + 1)) (x : ℝ) (w : Param n) : Param (n + 1) :=
  Fin.insertNth (α := fun _ => ℝ) p x w

theorem ins_same {n : ℕ} (p : Fin (n + 1)) (x : ℝ) (w : Param n) : ins p x w p = x :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) p x w

theorem ins_succAbove {n : ℕ} (p : Fin (n + 1)) (x : ℝ) (w : Param n) (j : Fin n) :
    ins p x w (p.succAbove j) = w j :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) p x w j

theorem param_ext_succAbove {n : ℕ} (p : Fin (n + 1)) {a b : Param (n + 1)} (hp : a p = b p)
    (h : ∀ j, a (p.succAbove j) = b (p.succAbove j)) : a = b := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove p i with hi | ⟨j, hj⟩
  · rw [hi]; exact hp
  · rw [hj]; exact h j

theorem sum_ins {n : ℕ} (p : Fin (n + 1)) (x : ℝ) (w : Param n) :
    ∑ i, ins p x w i = x + ∑ j, w j := by
  rw [Fin.sum_univ_succAbove _ p]
  simp only [ins_same, ins_succAbove]

theorem mem_stdSimplex_iff {n : ℕ} (u : Param n) :
    u ∈ stdSimplex n ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1 := Iff.rfl

theorem ins_mem_stdSimplex {n : ℕ} (p : Fin (n + 1)) (x : ℝ) (w : Param n) :
    ins p x w ∈ stdSimplex (n + 1) ↔ 0 ≤ x ∧ (∀ j, 0 ≤ w j) ∧ x + ∑ j, w j ≤ 1 := by
  rw [mem_stdSimplex_iff, sum_ins]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_, h1⟩
    · have h := h0 p
      rwa [ins_same] at h
    · intro j
      have h := h0 (p.succAbove j)
      rwa [ins_succAbove] at h
  · rintro ⟨hx, hw, hs⟩
    refine ⟨?_, hs⟩
    intro i
    rcases Fin.eq_self_or_eq_succAbove p i with hi | ⟨j, hj⟩
    · rw [hi, ins_same]; exact hx
    · rw [hj, ins_succAbove]; exact hw j

theorem isClosed_stdSimplex (n : ℕ) : IsClosed (stdSimplex n) := by
  have h : stdSimplex n =
      (⋂ i : Fin n, {u : Param n | 0 ≤ u i}) ∩ {u : Param n | ∑ i, u i ≤ 1} := by
    ext u
    simp only [mem_stdSimplex_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem measurableSet_stdSimplex (n : ℕ) : MeasurableSet (stdSimplex n) :=
  (isClosed_stdSimplex n).measurableSet

theorem isCompact_stdSimplex (n : ℕ) : IsCompact (stdSimplex n) := by
  have hI : IsCompact (Set.Icc (0 : Param n) (fun _ => (1 : ℝ))) := isCompact_Icc
  refine hI.of_isClosed_subset (isClosed_stdSimplex n) ?_
  intro u hu
  rw [mem_stdSimplex_iff] at hu
  refine Set.mem_Icc.2 ⟨Pi.le_def.2 fun i => hu.1 i, Pi.le_def.2 fun i => ?_⟩
  exact (Finset.single_le_sum (f := fun j => u j) (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hu.2

theorem continuous_ins {n : ℕ} (p : Fin (n + 1)) :
    Continuous (fun z : ℝ × Param n => ins p z.1 z.2) := by
  refine continuous_pi fun i => ?_
  rcases Fin.eq_self_or_eq_succAbove p i with hi | ⟨j, hj⟩
  · rw [hi]
    simp only [ins_same]
    exact continuous_fst
  · rw [hj]
    simp only [ins_succAbove]
    exact (continuous_apply j).comp continuous_snd

theorem indicator_congr_iff {α β M : Type*} [Zero M] {s : Set α} {t : Set β} {f : α → M}
    {g : β → M} {a : α} {b : β} (h : a ∈ s ↔ b ∈ t) (hfg : f a = g b) :
    s.indicator f a = t.indicator g b := by
  by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (h.1 ha), hfg]
  · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (fun hb => ha (h.2 hb))]

/-- Isolating coordinate `p` preserves Lebesgue measure. -/
theorem integral_ins {n : ℕ} (p : Fin (n + 1)) (f : Param (n + 1) → E) :
    ∫ z : ℝ × Param n, f (ins p z.1 z.2) = ∫ u, f u := by
  have h := ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) p).symm _).integral_comp' f
  exact h

omit [NormedSpace ℝ E] in
theorem integrable_ins {n : ℕ} (p : Fin (n + 1)) (f : Param (n + 1) → E) (hf : Integrable f) :
    Integrable (fun z : ℝ × Param n => f (ins p z.1 z.2)) := by
  have h := (((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) p).symm _).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _) (g := f)).2 hf
  exact h

/-- Fubini slicing of the standard simplex along coordinate `p`. -/
theorem simplex_slice_integral {n : ℕ} (p : Fin (n + 1)) (F : Param (n + 1) → E)
    (hF : Continuous F) :
    ∫ u in stdSimplex (n + 1), F u =
      ∫ w in stdSimplex n, ∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), F (ins p x w) := by
  have hint : Integrable ((stdSimplex (n + 1)).indicator F) :=
    (integrable_indicator_iff (measurableSet_stdSimplex _)).2
      (hF.continuousOn.integrableOn_compact (isCompact_stdSimplex _))
  have hint2 := integrable_ins p _ hint
  have hpt : ∀ w : Param n, (∫ x : ℝ, (stdSimplex (n + 1)).indicator F (ins p x w)) =
      (stdSimplex n).indicator
        (fun w => ∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), F (ins p x w)) w := by
    intro w
    by_cases hw : w ∈ stdSimplex n
    · have hR : (stdSimplex n).indicator
          (fun w => ∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), F (ins p x w)) w =
            ∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), F (ins p x w) := Set.indicator_of_mem hw _
      rw [hR, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      refine indicator_congr_iff ?_ rfl
      rw [ins_mem_stdSimplex, Set.mem_Icc]
      rw [mem_stdSimplex_iff] at hw
      constructor
      · rintro ⟨h1, _, h3⟩
        exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hw.1, by linarith⟩
    · have hR : (stdSimplex n).indicator
          (fun w => ∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), F (ins p x w)) w = 0 :=
        Set.indicator_of_notMem hw _
      have hz : ∀ x : ℝ, (stdSimplex (n + 1)).indicator F (ins p x w) = 0 := by
        intro x
        refine Set.indicator_of_notMem (fun hmem => hw ?_) _
        rw [ins_mem_stdSimplex] at hmem
        rw [mem_stdSimplex_iff]
        exact ⟨hmem.2.1, by linarith [hmem.1, hmem.2.2]⟩
      rw [hR]
      simp only [hz, integral_zero]
  calc ∫ u in stdSimplex (n + 1), F u
      = ∫ u, (stdSimplex (n + 1)).indicator F u :=
        (integral_indicator (measurableSet_stdSimplex _)).symm
    _ = ∫ z : ℝ × Param n, (stdSimplex (n + 1)).indicator F (ins p z.1 z.2) :=
        (integral_ins p _).symm
    _ = ∫ w : Param n, ∫ x : ℝ, (stdSimplex (n + 1)).indicator F (ins p x w) :=
        integral_prod_symm _ hint2
    _ = ∫ w : Param n, (stdSimplex n).indicator
          (fun w => ∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), F (ins p x w)) w :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∫ w in stdSimplex n, ∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), F (ins p x w) :=
        integral_indicator (measurableSet_stdSimplex _)

theorem hasDerivAt_ins {n : ℕ} (p : Fin (n + 1)) (w : Param n) (x : ℝ) :
    HasDerivAt (fun x : ℝ => ins p x w) (Pi.single p (1 : ℝ)) x := by
  refine hasDerivAt_pi.2 fun i => ?_
  rcases Fin.eq_self_or_eq_succAbove p i with hi | ⟨j, hj⟩
  · rw [hi]
    simp only [ins_same, Pi.single_eq_same]
    exact hasDerivAt_id' x
  · rw [hj]
    simp only [ins_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne p j)]
    exact hasDerivAt_const x (w j)

/-- FTC on one slice in direction `p`. -/
theorem slice_ftc [CompleteSpace E] {n : ℕ} (p : Fin (n + 1)) (g : Param (n + 1) → E)
    (hg : ContDiff ℝ 1 g) (w : Param n) (b : ℝ) (hb : 0 ≤ b) :
    ∫ x in Set.Icc (0 : ℝ) b, fderiv ℝ g (ins p x w) (Pi.single p (1 : ℝ)) =
      g (ins p b w) - g (ins p 0 w) := by
  have hcont : Continuous (fun x : ℝ => ins p x w) :=
    (continuous_ins p).comp (continuous_id.prodMk continuous_const)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun x : ℝ => g (ins p x w))
        (fderiv ℝ g (ins p x w) (Pi.single p (1 : ℝ))) x := by
    intro x _
    have hG : HasFDerivAt g (fderiv ℝ g (ins p x w)) (ins p x w) :=
      (hg.differentiable one_ne_zero _).hasFDerivAt
    exact hG.comp_hasDerivAt x (hasDerivAt_ins p w x)
  have hc' : Continuous (fun x : ℝ => fderiv ℝ g (ins p x w) (Pi.single p (1 : ℝ))) :=
    ((hg.continuous_fderiv one_ne_zero).comp hcont).clm_apply continuous_const
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc'.intervalIntegrable 0 b)

/-- Divergence theorem, slice form: the slanted face is parametrised by dropping coordinate `p`. -/
theorem simplex_divergence_slice [CompleteSpace E] {n : ℕ} (p : Fin (n + 1))
    (g : Param (n + 1) → E) (hg : ContDiff ℝ 1 g) :
    ∫ u in stdSimplex (n + 1), fderiv ℝ g u (Pi.single p (1 : ℝ)) =
      (∫ w in stdSimplex n, g (ins p (1 - ∑ i, w i) w)) - ∫ w in stdSimplex n, g (ins p 0 w) := by
  have hF : Continuous (fun u => fderiv ℝ g u (Pi.single p (1 : ℝ))) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpt : ∀ w ∈ stdSimplex n,
      (∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), fderiv ℝ g (ins p x w) (Pi.single p (1 : ℝ))) =
        g (ins p (1 - ∑ i, w i) w) - g (ins p 0 w) := by
    intro w hw
    rw [mem_stdSimplex_iff] at hw
    exact slice_ftc p g hg w _ (by linarith [hw.2])
  have hc1 : Continuous (fun w : Param n => g (ins p (1 - ∑ i, w i) w)) :=
    hg.continuous.comp ((continuous_ins p).comp
      ((continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)).prodMk
        continuous_id))
  have hc2 : Continuous (fun w : Param n => g (ins p 0 w)) :=
    hg.continuous.comp ((continuous_ins p).comp (continuous_const.prodMk continuous_id))
  refine (simplex_slice_integral p _ hF).trans ?_
  refine (setIntegral_congr_fun (measurableSet_stdSimplex n) hpt).trans ?_
  exact integral_sub (hc1.continuousOn.integrableOn_compact (isCompact_stdSimplex n))
    (hc2.continuousOn.integrableOn_compact (isCompact_stdSimplex n))

/-! ### Change of variables on the slanted face -/

/-- `(x, r) ↦ (1 - ∑ r - x, r)`: a fibrewise reflection, an involution of `ℝ × ℝ^m`. -/
def slantFun (m : ℕ) (z : ℝ × Param m) : ℝ × Param m := ((1 - ∑ i, z.2 i) - z.1, z.2)

theorem slantFun_involutive (m : ℕ) : Function.Involutive (slantFun m) := by
  intro z
  refine Prod.ext ?_ rfl
  show (1 - ∑ i, z.2 i) - ((1 - ∑ i, z.2 i) - z.1) = z.1
  ring

theorem continuous_slantFun (m : ℕ) : Continuous (slantFun m) := by
  have h : Continuous (fun z : ℝ × Param m => ((1 - ∑ i, z.2 i) - z.1, z.2)) :=
    ((continuous_const.sub (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp continuous_snd)).sub continuous_fst).prodMk continuous_snd
  exact h

theorem measurable_slantFun (m : ℕ) : Measurable (slantFun m) :=
  (continuous_slantFun m).measurable

noncomputable def slantEquiv (m : ℕ) : (ℝ × Param m) ≃ᵐ (ℝ × Param m) :=
  MeasurableEquiv.ofInvolutive (slantFun m) (slantFun_involutive m) (measurable_slantFun m)

theorem measurePreserving_slantFun (m : ℕ) :
    MeasurePreserving (slantFun m)
      ((volume : Measure ℝ).prod (volume : Measure (Param m)))
      ((volume : Measure ℝ).prod (volume : Measure (Param m))) := by
  have hgc : Continuous (fun z : Param m × ℝ => (1 - ∑ i, z.1 i) - z.2) :=
    (continuous_const.sub (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp continuous_fst)).sub continuous_snd
  have hg : Measurable (Function.uncurry fun (r : Param m) (x : ℝ) => (1 - ∑ i, r i) - x) :=
    hgc.measurable
  have h1 : MeasurePreserving (fun z : Param m × ℝ => (z.1, (1 - ∑ i, z.1 i) - z.2))
      ((volume : Measure (Param m)).prod (volume : Measure ℝ))
      ((volume : Measure (Param m)).prod (volume : Measure ℝ)) :=
    (MeasurePreserving.id (volume : Measure (Param m))).skew_product
      (g := fun (r : Param m) (x : ℝ) => (1 - ∑ i, r i) - x) hg
      (Filter.Eventually.of_forall fun r =>
        (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 - ∑ i, r i)).map_eq)
  have hs1 : MeasurePreserving (Prod.swap : ℝ × Param m → Param m × ℝ)
      ((volume : Measure ℝ).prod (volume : Measure (Param m)))
      ((volume : Measure (Param m)).prod (volume : Measure ℝ)) := Measure.measurePreserving_swap
  have hs2 : MeasurePreserving (Prod.swap : Param m × ℝ → ℝ × Param m)
      ((volume : Measure (Param m)).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Param m))) := Measure.measurePreserving_swap
  exact hs2.comp (h1.comp hs1)

theorem measurePreserving_slantEquiv (m : ℕ) : MeasurePreserving (slantEquiv m) :=
  measurePreserving_slantFun m

theorem ins_succ_ins_zero {m : ℕ} (q : Fin (m + 1)) (y x : ℝ) (r : Param m) :
    ins q.succ y (ins 0 x r) = ins 0 x (ins q y r) := by
  refine param_ext_succAbove 0 ?_ fun j => ?_
  · calc ins q.succ y (ins 0 x r) 0
        = ins q.succ y (ins 0 x r) (q.succ.succAbove 0) :=
          congrArg (ins q.succ y (ins 0 x r)) (Fin.succ_succAbove_zero q).symm
      _ = ins 0 x r 0 := ins_succAbove _ _ _ _
      _ = x := ins_same _ _ _
      _ = ins 0 x (ins q y r) 0 := (ins_same _ _ _).symm
  · rw [ins_succAbove 0 x (ins q y r) j]
    rcases Fin.eq_self_or_eq_succAbove q j with hj | ⟨l, hl⟩
    · rw [hj]
      calc ins q.succ y (ins 0 x r) (Fin.succAbove 0 q)
          = ins q.succ y (ins 0 x r) q.succ := rfl
        _ = y := ins_same _ _ _
        _ = ins q y r q := (ins_same _ _ _).symm
    · rw [hl]
      calc ins q.succ y (ins 0 x r) (Fin.succAbove 0 (q.succAbove l))
          = ins q.succ y (ins 0 x r) (q.succ.succAbove l.succ) :=
            congrArg (ins q.succ y (ins 0 x r)) (Fin.succ_succAbove_succ q l).symm
        _ = ins 0 x r l.succ := ins_succAbove _ _ _ _
        _ = ins 0 x r (Fin.succAbove 0 l) := rfl
        _ = r l := ins_succAbove _ _ _ _
        _ = ins q y r (q.succAbove l) := (ins_succAbove _ _ _ _).symm

/-- The slanted face parametrised by dropping coordinate `q.succ` equals the one dropping coordinate 0. -/
theorem slant_reparam {m : ℕ} (q : Fin (m + 1)) (G : Param (m + 1 + 1) → E) :
    ∫ w in stdSimplex (m + 1), G (ins q.succ (1 - ∑ i, w i) w) =
      ∫ v in stdSimplex (m + 1), G (ins 0 (1 - ∑ i, v i) v) := by
  have hpt : ∀ z : ℝ × Param m,
      (stdSimplex (m + 1)).indicator (fun w => G (ins q.succ (1 - ∑ i, w i) w)) (ins 0 z.1 z.2) =
        (stdSimplex (m + 1)).indicator (fun v => G (ins 0 (1 - ∑ i, v i) v))
          (ins q ((1 - ∑ i, z.2 i) - z.1) z.2) := by
    intro z
    refine indicator_congr_iff ?_ ?_
    · rw [ins_mem_stdSimplex, ins_mem_stdSimplex]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by linarith, h2, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by linarith, h2, by linarith⟩
    · show G (ins q.succ (1 - ∑ i, ins 0 z.1 z.2 i) (ins 0 z.1 z.2)) =
        G (ins 0 (1 - ∑ i, ins q ((1 - ∑ i, z.2 i) - z.1) z.2 i)
          (ins q ((1 - ∑ i, z.2 i) - z.1) z.2))
      have e1 : 1 - ∑ i, ins 0 z.1 z.2 i = (1 - ∑ i, z.2 i) - z.1 := by
        rw [sum_ins]; ring
      have e2 : 1 - ∑ i, ins q ((1 - ∑ i, z.2 i) - z.1) z.2 i = z.1 := by
        rw [sum_ins]; ring
      rw [e1, e2, ins_succ_ins_zero]
  rw [← integral_indicator (measurableSet_stdSimplex _),
    ← integral_indicator (measurableSet_stdSimplex _)]
  calc ∫ w, (stdSimplex (m + 1)).indicator (fun w => G (ins q.succ (1 - ∑ i, w i) w)) w
      = ∫ z : ℝ × Param m,
          (stdSimplex (m + 1)).indicator (fun w => G (ins q.succ (1 - ∑ i, w i) w))
            (ins 0 z.1 z.2) := (integral_ins 0 _).symm
    _ = ∫ z : ℝ × Param m,
          (stdSimplex (m + 1)).indicator (fun v => G (ins 0 (1 - ∑ i, v i) v))
            (ins q ((1 - ∑ i, z.2 i) - z.1) z.2) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∫ z : ℝ × Param m,
          (stdSimplex (m + 1)).indicator (fun v => G (ins 0 (1 - ∑ i, v i) v))
            (ins q z.1 z.2) :=
        (measurePreserving_slantEquiv m).integral_comp'
          (fun z : ℝ × Param m =>
            (stdSimplex (m + 1)).indicator (fun v => G (ins 0 (1 - ∑ i, v i) v)) (ins q z.1 z.2))
    _ = ∫ v, (stdSimplex (m + 1)).indicator (fun v => G (ins 0 (1 - ∑ i, v i) v)) v :=
        integral_ins q _

theorem slant_reparam_all {k : ℕ} (p : Fin (k + 1)) (G : Param (k + 1) → E) :
    ∫ w in stdSimplex k, G (ins p (1 - ∑ i, w i) w) =
      ∫ v in stdSimplex k, G (ins 0 (1 - ∑ i, v i) v) := by
  rcases Fin.eq_zero_or_eq_succ p with hp | ⟨q, hq⟩
  · rw [hp]
  · cases k with
    | zero => exact q.elim0
    | succ m =>
      rw [hq]
      exact slant_reparam q G

/-- (A) Divergence theorem on the standard simplex, coordinate `p`. Both faces are written through the
parametrisations used by `simplexFace`: face 0 (slanted) and face `p.succ` (`u_p = 0`). -/
theorem simplex_divergence [CompleteSpace E] {k : ℕ} (p : Fin (k + 1)) (g : Param (k + 1) → E)
    (hg : ContDiff ℝ 1 g) :
    ∫ u in stdSimplex (k + 1), fderiv ℝ g u (Pi.single p (1 : ℝ)) =
      (∫ v in stdSimplex k, g (ins 0 (1 - ∑ i, v i) v)) - ∫ v in stdSimplex k, g (ins p 0 v) := by
  rw [simplex_divergence_slice p g hg, slant_reparam_all p g]

end StokesParam

/-! ## Stokes in ALL degrees, modulo one analytic hypothesis (hodge-stokes-assembly).

Nothing here proves the Hodge conjecture. This is Stokes' theorem for the statement's own simplices:
for a smooth k-form ω on `HSpace n` and a smooth (k+1)-chain b,
`period ω (boundary k b) = period (fun x => extDeriv ω x) b`,
PROVIDED the divergence identity on the parameter simplex (`DivHyp k`, an explicit hypothesis; it is
the statement of `simplex_divergence` in stokes-param.lean, specialised to values in ℂ).

Conventions (same as stokes-s1.lean / stokes-param.lean):
* affine coordinates of a barycentric point `T` of a (k+1)-simplex: `u j = T j.succ`;
* face 0 is the slanted face `v ↦ ins 0 (1 - ∑ v) v`; face `p.succ` is `u_p = 0`: `v ↦ ins p 0 v`;
* coefficient functions of the pulled-back form: `cf ω G i t = ω (G t) (∂G/∂u_j, j ≠ i, in order)`;
* `extDeriv` on the coordinate frame is `∑ i, (-1)^i ∂_i (cf i)`; the slanted face integrand is
  `∑ i, (-1)^i cf i`; the face `u_p = 0` integrand is `cf p`. Sign of Stokes: +. -/

noncomputable section StokesGen

/-! ### 0. The parameter simplex (compact, convex, every point comes from a barycentric point) -/

/-- Copied from tangency.lean (checked there). -/
theorem param_exists_bary {j : ℕ} {p : Param j} (hp : p ∈ stdSimplex j) :
    ∃ t : BarySimplex j, (fun i : Fin j => t.val i.succ) = p := by
  obtain ⟨hp1, hp2⟩ := hp
  have ht : (Fin.cons (1 - ∑ i, p i) p : Fin (j + 1) → ℝ) ∈ _root_.stdSimplex ℝ (Fin (j + 1)) := by
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) i
      · rw [Fin.cons_zero]
        linarith
      · rw [Fin.cons_succ]
        exact hp1 k
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      ring
  refine ⟨⟨_, ht⟩, ?_⟩
  funext i
  simp only [Fin.cons_succ]

/-- Copied from tangency.lean (checked there). -/
theorem convex_paramSimplex (j : ℕ) : Convex ℝ (stdSimplex j) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨fun i => ?_, ?_⟩
  · show 0 ≤ a * x i + b * y i
    exact add_nonneg (mul_nonneg ha (hx1 i)) (mul_nonneg hb (hy1 i))
  · show ∑ i, (a * x i + b * y i) ≤ 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hx2 ha
    have h2 := mul_le_mul_of_nonneg_left hy2 hb
    linarith

theorem paramSimplex_isClosed (m : ℕ) : IsClosed (stdSimplex m) := by
  have h : stdSimplex m =
      (⋂ i : Fin m, {u : Param m | 0 ≤ u i}) ∩ {u : Param m | ∑ i, u i ≤ 1} := by
    ext u
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨Set.mem_iInter.mpr h0, h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨Set.mem_iInter.mp h0, h1⟩
  rw [h]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem paramSimplex_isCompact (m : ℕ) : IsCompact (stdSimplex m) := by
  have hI : IsCompact (Set.Icc (0 : Param m) (fun _ => (1 : ℝ))) := isCompact_Icc
  refine hI.of_isClosed_subset (paramSimplex_isClosed m) ?_
  intro u hu
  obtain ⟨hu1, hu2⟩ := hu
  refine Set.mem_Icc.2 ⟨Pi.le_def.2 fun i => hu1 i, Pi.le_def.2 fun i => ?_⟩
  exact (Finset.single_le_sum (f := fun j => u j) (fun j _ => hu1 j) (Finset.mem_univ i)).trans hu2

/-! ### 1. Inserting a coordinate (same `ins` as stokes-param.lean) and the face maps -/

/-- The sum of the coordinates, as a continuous linear functional. -/
def sumL (m : ℕ) : Param m →L[ℝ] ℝ where
  toFun v := ∑ l, v l
  map_add' a b := by
    show ∑ l, (a l + b l) = ∑ l, a l + ∑ l, b l
    exact Finset.sum_add_distrib
  map_smul' c a := by
    show ∑ l, c * a l = c * ∑ l, a l
    exact (Finset.mul_sum ..).symm
  cont := continuous_finsetSum _ fun l _ => continuous_apply l

theorem sumL_apply (m : ℕ) (v : Param m) : sumL m v = ∑ l, v l := rfl

theorem sumL_single (m : ℕ) (i : Fin m) : sumL m (Pi.single i (1 : ℝ)) = 1 := by
  rw [sumL_apply]
  refine (Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)).trans ?_
  · rw [Pi.single_eq_of_ne hj]
  · rw [Pi.single_eq_same]

theorem negSumL_apply (m : ℕ) (v : Param m) : (-sumL m) v = -(∑ l, v l) := by
  first
  | rfl
  | simp [sumL_apply]

/-- The linear map `v ↦ ins p (lam v) v`. -/
def insL {m : ℕ} (p : Fin (m + 1)) (lam : Param m →L[ℝ] ℝ) : Param m →L[ℝ] Param (m + 1) :=
  ContinuousLinearMap.pi (fun j : Fin (m + 1) =>
    Fin.insertNth (α := fun _ => Param m →L[ℝ] ℝ) p lam
      (fun l : Fin m => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) l) j)

theorem insL_apply {m : ℕ} (p : Fin (m + 1)) (lam : Param m →L[ℝ] ℝ) (v : Param m) :
    insL p lam v = ins p (lam v) v := by
  refine param_ext_succAbove p ?_ fun j => ?_
  · exact (congrArg (fun T : Param m →L[ℝ] ℝ => T v)
      (Fin.insertNth_apply_same (α := fun _ => Param m →L[ℝ] ℝ) p lam
        (fun l : Fin m => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) l))).trans
      (ins_same p (lam v) v).symm
  · exact (congrArg (fun T : Param m →L[ℝ] ℝ => T v)
      (Fin.insertNth_apply_succAbove (α := fun _ => Param m →L[ℝ] ℝ) p lam
        (fun l : Fin m => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) l) j)).trans
      (ins_succAbove p (lam v) v j).symm

theorem insL_zero_apply {m : ℕ} (p : Fin (m + 1)) (v : Param m) : insL p 0 v = ins p 0 v :=
  insL_apply p 0 v

theorem ins_zero_single {m : ℕ} (p : Fin (m + 1)) (l : Fin m) :
    ins p 0 (Pi.single l (1 : ℝ)) = Pi.single (p.succAbove l) (1 : ℝ) := by
  refine param_ext_succAbove p ?_ fun j => ?_
  · rw [ins_same, Pi.single_eq_of_ne (Fin.succAbove_ne p l).symm]
  · rw [ins_succAbove]
    by_cases hjl : j = l
    · rw [hjl, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hjl,
        Pi.single_eq_of_ne (fun h => hjl (Fin.succAbove_right_injective h))]

theorem ins_neg_single {m : ℕ} (l : Fin m) :
    ins (0 : Fin (m + 1)) (-1) (Pi.single l (1 : ℝ)) =
      (Pi.single l.succ (1 : ℝ) : Param (m + 1)) - Pi.single (0 : Fin (m + 1)) (1 : ℝ) := by
  refine param_ext_succAbove 0 ?_ fun j => ?_
  · show ins (0 : Fin (m + 1)) (-1) (Pi.single l (1 : ℝ)) 0 =
      (Pi.single l.succ (1 : ℝ) : Param (m + 1)) 0 -
        (Pi.single (0 : Fin (m + 1)) (1 : ℝ) : Param (m + 1)) 0
    rw [ins_same, Pi.single_eq_of_ne (Fin.succ_ne_zero l).symm, Pi.single_eq_same]
    norm_num
  · show ins (0 : Fin (m + 1)) (-1) (Pi.single l (1 : ℝ)) ((0 : Fin (m + 1)).succAbove j) =
      (Pi.single l.succ (1 : ℝ) : Param (m + 1)) ((0 : Fin (m + 1)).succAbove j) -
        (Pi.single (0 : Fin (m + 1)) (1 : ℝ) : Param (m + 1)) ((0 : Fin (m + 1)).succAbove j)
    rw [ins_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne 0 j), sub_zero,
      Fin.succAbove_zero_apply]
    by_cases hjl : j = l
    · rw [hjl, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hjl, Pi.single_eq_of_ne (fun h => hjl (Fin.succ_inj.mp h))]

theorem insL_zero_single {m : ℕ} (p : Fin (m + 1)) (l : Fin m) :
    insL p 0 (Pi.single l (1 : ℝ)) = Pi.single (p.succAbove l) (1 : ℝ) :=
  (insL_zero_apply p _).trans (ins_zero_single p l)

/-- The tangent frame of the slanted face: `∂/∂v_l ↦ e_{l+1} - e_0`. -/
theorem insL_slant_single {m : ℕ} (l : Fin m) :
    insL (0 : Fin (m + 1)) (-sumL m) (Pi.single l (1 : ℝ)) =
      (Pi.single l.succ (1 : ℝ) : Param (m + 1)) - Pi.single (0 : Fin (m + 1)) (1 : ℝ) := by
  have h1 : (-sumL m) (Pi.single l (1 : ℝ)) = -1 :=
    (negSumL_apply m _).trans (congrArg (fun x : ℝ => -x) (sumL_single m l))
  exact (insL_apply 0 (-sumL m) _).trans
    ((congrArg (fun x : ℝ => ins (0 : Fin (m + 1)) x (Pi.single l (1 : ℝ))) h1).trans
      (ins_neg_single l))

/-- The slanted face map is affine: `ins 0 (1 - ∑ v) v = e_0 + L v`. -/
theorem slant_eq {m : ℕ} (v : Param m) :
    ins (0 : Fin (m + 1)) (1 - ∑ i, v i) v =
      (Pi.single (0 : Fin (m + 1)) (1 : ℝ) : Param (m + 1)) + insL 0 (-sumL m) v := by
  rw [insL_apply, negSumL_apply]
  refine param_ext_succAbove 0 ?_ fun j => ?_
  · show ins (0 : Fin (m + 1)) (1 - ∑ i, v i) v 0 =
      (Pi.single (0 : Fin (m + 1)) (1 : ℝ) : Param (m + 1)) 0 +
        ins (0 : Fin (m + 1)) (-(∑ l, v l)) v 0
    rw [ins_same, ins_same, Pi.single_eq_same]
    ring
  · show ins (0 : Fin (m + 1)) (1 - ∑ i, v i) v ((0 : Fin (m + 1)).succAbove j) =
      (Pi.single (0 : Fin (m + 1)) (1 : ℝ) : Param (m + 1)) ((0 : Fin (m + 1)).succAbove j) +
        ins (0 : Fin (m + 1)) (-(∑ l, v l)) v ((0 : Fin (m + 1)).succAbove j)
    rw [ins_succAbove, ins_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne 0 j), zero_add]

theorem slant_fun_eq (m : ℕ) :
    (fun v : Param m => ins (0 : Fin (m + 1)) (1 - ∑ i, v i) v) =
      fun v : Param m =>
        (Pi.single (0 : Fin (m + 1)) (1 : ℝ) : Param (m + 1)) + insL 0 (-sumL m) v :=
  funext fun v => slant_eq v

theorem slant_continuous (m : ℕ) :
    Continuous (fun v : Param m => ins (0 : Fin (m + 1)) (1 - ∑ i, v i) v) := by
  rw [slant_fun_eq m]
  exact continuous_const.add (insL (0 : Fin (m + 1)) (-sumL m)).continuous

theorem flat_fun_eq {m : ℕ} (p : Fin (m + 1)) :
    (fun v : Param m => ins p 0 v) = ⇑(insL p 0) :=
  funext fun v => (insL_zero_apply p v).symm

/-! ### 2. The faces of a (k+1)-simplex in affine coordinates (generalises `face_param`) -/

theorem faceMap_val {k : ℕ} (i : Fin (k + 2)) (t : BarySimplex k) (j : Fin (k + 2)) :
    (_root_.stdSimplex.map i.succAbove t).val j =
      ∑ l : Fin (k + 1), if i.succAbove l = j then t.val l else 0 :=
  (FunOnFinite.linearMap_apply_apply ℝ ℝ i.succAbove t.val j).trans (Finset.sum_filter _ _)

theorem faceMap_hit {k : ℕ} (i : Fin (k + 2)) (t : BarySimplex k) (l : Fin (k + 1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove l) = t.val l := by
  rw [faceMap_val]
  refine (Finset.sum_eq_single l (fun l' _ hl' => ?_)
    (fun h => absurd (Finset.mem_univ l) h)).trans (if_pos rfl)
  exact if_neg (fun h => hl' (Fin.succAbove_right_injective h))

theorem faceMap_miss {k : ℕ} (i : Fin (k + 2)) (t : BarySimplex k) :
    (_root_.stdSimplex.map i.succAbove t).val i = 0 := by
  rw [faceMap_val]
  exact Finset.sum_eq_zero fun l _ => if_neg (Fin.succAbove_ne i l)

/-- Face 0 (skip vertex 0) is the slanted face. -/
theorem face0_param {k : ℕ} (t : BarySimplex k) :
    (fun j : Fin (k + 1) => (_root_.stdSimplex.map (0 : Fin (k + 2)).succAbove t).val j.succ) =
      ins (0 : Fin (k + 1)) (1 - ∑ l : Fin k, t.val l.succ) (fun l : Fin k => t.val l.succ) := by
  have hsum : t.val 0 + ∑ l : Fin k, t.val l.succ = 1 :=
    (Fin.sum_univ_succ t.val).symm.trans t.property.2
  funext j
  show (_root_.stdSimplex.map (0 : Fin (k + 2)).succAbove t).val j.succ =
    ins (0 : Fin (k + 1)) (1 - ∑ l : Fin k, t.val l.succ) (fun l : Fin k => t.val l.succ) j
  have h := faceMap_hit (0 : Fin (k + 2)) t j
  rw [Fin.succAbove_zero_apply] at h
  refine h.trans ?_
  rcases Fin.eq_self_or_eq_succAbove (0 : Fin (k + 1)) j with hj | ⟨l, hl⟩
  · rw [hj, ins_same]
    linarith
  · rw [hl, ins_succAbove]
    exact congrArg t.val (Fin.succAbove_zero_apply l)

/-- Face `p.succ` (skip vertex `p + 1`) is the face `u_p = 0`. -/
theorem faceSucc_param {k : ℕ} (p : Fin (k + 1)) (t : BarySimplex k) :
    (fun j : Fin (k + 1) => (_root_.stdSimplex.map p.succ.succAbove t).val j.succ) =
      ins p 0 (fun l : Fin k => t.val l.succ) := by
  funext j
  show (_root_.stdSimplex.map p.succ.succAbove t).val j.succ =
    ins p 0 (fun l : Fin k => t.val l.succ) j
  rcases Fin.eq_self_or_eq_succAbove p j with hj | ⟨l, hl⟩
  · rw [hj, ins_same]
    exact faceMap_miss p.succ t
  · rw [hl, ins_succAbove]
    have h := faceMap_hit p.succ t l.succ
    rw [Fin.succ_succAbove_succ] at h
    exact h

/-! ### 3. Independence of the chosen extension, all degrees (generalises `curve_congr`) -/

/-- The integrand of `simplexPeriod` only depends on the map on the closed parameter simplex:
two maps that agree on `stdSimplex k` give the same integral (no smoothness needed). Reason: on the
interior they agree near each point, so their derivatives agree; the frontier of a convex set is
Lebesgue-null. -/
theorem simplexIntegrand_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (ω : E → E [⋀^Fin k]→L[ℝ] ℂ) (H K : Param k → E)
    (hagree : ∀ u ∈ stdSimplex k, H u = K u) :
    (∫ t in stdSimplex k, ω (H t) (fun j : Fin k => fderiv ℝ H t (Pi.single j (1 : ℝ)))) =
      ∫ t in stdSimplex k, ω (K t) (fun j : Fin k => fderiv ℝ K t (Pi.single j (1 : ℝ))) := by
  have hfr : (volume : Measure (Param k)) (frontier (stdSimplex k)) = 0 :=
    Convex.addHaar_frontier (volume : Measure (Param k)) (convex_paramSimplex k)
  have hae : interior (stdSimplex k) =ᵐ[(volume : Measure (Param k))] stdSimplex k :=
    interior_ae_eq_of_null_frontier hfr
  have hpt : ∀ t ∈ interior (stdSimplex k),
      ω (H t) (fun j : Fin k => fderiv ℝ H t (Pi.single j (1 : ℝ))) =
        ω (K t) (fun j : Fin k => fderiv ℝ K t (Pi.single j (1 : ℝ))) := by
    intro t ht
    have hev : Filter.EventuallyEq (nhds t) H K :=
      Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds ht)
        (fun u hu => hagree u (interior_subset hu))
    have hfd : fderiv ℝ H t = fderiv ℝ K t := hev.fderiv_eq
    rw [hfd, hagree t (interior_subset ht)]
  calc (∫ t in stdSimplex k, ω (H t) (fun j : Fin k => fderiv ℝ H t (Pi.single j (1 : ℝ))))
      = ∫ t in interior (stdSimplex k),
          ω (H t) (fun j : Fin k => fderiv ℝ H t (Pi.single j (1 : ℝ))) :=
        (setIntegral_congr_set hae).symm
    _ = ∫ t in interior (stdSimplex k),
          ω (K t) (fun j : Fin k => fderiv ℝ K t (Pi.single j (1 : ℝ))) :=
        setIntegral_congr_fun measurableSet_interior hpt
    _ = ∫ t in stdSimplex k, ω (K t) (fun j : Fin k => fderiv ℝ K t (Pi.single j (1 : ℝ))) :=
        setIntegral_congr_set hae

/-- The period of a k-form on face i of a smooth (k+1)-simplex, as an integral over the parameter
k-simplex in the affine coordinates of the big simplex. `A` is the (affine) face map, `L` its
derivative. Generalises `face_period`. -/
theorem face_period_gen {n k : ℕ} (ω : AmbientForm (HSpace n) k) (s : Simplex (k + 1) (HSpace n))
    (hs : IsSmoothSimplex s) (i : Fin (k + 2)) (A : Param k → Param (k + 1))
    (L : Param k →L[ℝ] Param (k + 1)) (hA : ∀ v, HasFDerivAt A L v)
    (hAs : ∀ r : ℕ, ContDiff ℝ r A)
    (hface : ∀ t : BarySimplex k,
      (fun j : Fin (k + 1) => (_root_.stdSimplex.map i.succAbove t).val j.succ) =
        A (fun l : Fin k => t.val l.succ)) :
    simplexPeriod ω (simplexFace s i) =
      ∫ v in stdSimplex k, ω (simplexExtension s (A v))
        (fun l : Fin k => fderiv ℝ (simplexExtension s) (A v) (L (Pi.single l (1 : ℝ)))) := by
  obtain ⟨hGr, hGs⟩ := simplexExtension_spec hs
  have hfaceEq : ∀ t : BarySimplex k,
      simplexFace s i t = simplexExtension s (A (fun l : Fin k => t.val l.succ)) := by
    intro t
    calc simplexFace s i t = s (_root_.stdSimplex.map i.succAbove t) := rfl
      _ = simplexExtension s (fun j => (_root_.stdSimplex.map i.succAbove t).val j.succ) :=
          (hGs _).symm
      _ = simplexExtension s (A (fun l : Fin k => t.val l.succ)) :=
          congrArg (simplexExtension s) (hface t)
  have hsF : IsSmoothSimplex (simplexFace s i) :=
    ⟨fun v : Param k => simplexExtension s (A v), fun r => (hGr r).comp (hAs r),
      fun t => (hfaceEq t).symm⟩
  obtain ⟨-, hHs⟩ := simplexExtension_spec hsF
  have hagree : ∀ u ∈ stdSimplex k,
      simplexExtension (simplexFace s i) u = simplexExtension s (A u) := by
    intro u hu
    obtain ⟨t, ht⟩ := param_exists_bary hu
    rw [← ht]
    exact (hHs t).trans (hfaceEq t)
  have hstep : simplexPeriod ω (simplexFace s i) =
      ∫ v in stdSimplex k, ω (simplexExtension s (A v))
        (fun l : Fin k => fderiv ℝ (fun v : Param k => simplexExtension s (A v)) v
          (Pi.single l (1 : ℝ))) :=
    simplexIntegrand_congr ω (simplexExtension (simplexFace s i))
      (fun v : Param k => simplexExtension s (A v)) hagree
  have hd : ∀ v : Param k, fderiv ℝ (fun v : Param k => simplexExtension s (A v)) v =
      (fderiv ℝ (simplexExtension s) (A v)).comp L := by
    intro v
    have hG : HasFDerivAt (simplexExtension s) (fderiv ℝ (simplexExtension s) (A v)) (A v) :=
      ((hGr 1).differentiable (by norm_num) _).hasFDerivAt
    exact (hG.comp v (hA v)).fderiv
  refine hstep.trans ?_
  refine setIntegral_congr_fun (paramSimplex_isClosed k).measurableSet (fun v _ => ?_)
  exact congrArg (fun M : Param k →L[ℝ] HSpace n =>
    ω (simplexExtension s (A v)) (fun l : Fin k => M (Pi.single l (1 : ℝ)))) (hd v)

/-! ### 4. The algebra: coefficient functions, `extDeriv` on the coordinate frame, the slanted frame -/

/-- Coefficient functions of the pulled-back k-form `G^*ω` on `Param (k+1)`: the value on the
coordinate frame with `e_i` omitted. -/
def cf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (ω : E → E [⋀^Fin k]→L[ℝ] ℂ) (G : Param (k + 1) → E) (i : Fin (k + 1)) : Param (k + 1) → ℂ :=
  fun t => ω (G t) (fun j : Fin k => fderiv ℝ G t (Pi.single (i.succAbove j) (1 : ℝ)))

/-- Evaluation `(α, v) ↦ α v` of alternating maps is smooth (it is a continuous polynomial). -/
theorem altEval_contDiff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ContDiff ℝ 1 (fun q : (E [⋀^Fin k]→L[ℝ] ℂ) × (Fin k → E) => q.1 q.2) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h := (ContinuousLinearMap.cpolynomialAt_uncurry_of_multilinear
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ :
      (E [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℂ)
    (x := x)).contDiffAt (n := 1)
  first
  | exact h
  | simpa using h

theorem cf_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (ω : E → E [⋀^Fin k]→L[ℝ] ℂ) (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (G : Param (k + 1) → E) (hG : ∀ r : ℕ, ContDiff ℝ r G) (i : Fin (k + 1)) :
    ContDiff ℝ 1 (cf ω G i) := by
  have hω1 : ContDiff ℝ 1 ω := by exact_mod_cast hω 1
  have hG1 : ContDiff ℝ 1 G := by exact_mod_cast hG 1
  have hG2 : ContDiff ℝ 2 G := by exact_mod_cast hG 2
  have hF : ContDiff ℝ 1 (fderiv ℝ G) := hG2.fderiv_right (m := 1) (le_of_eq one_add_one_eq_two)
  have hA : ContDiff ℝ 1 (fun t : Param (k + 1) => ω (G t)) := hω1.comp hG1
  have hB : ContDiff ℝ 1 (fun t : Param (k + 1) =>
      (fun j : Fin k => fderiv ℝ G t (Pi.single (i.succAbove j) (1 : ℝ)))) :=
    contDiff_pi.mpr fun j => hF.clm_apply contDiff_const
  exact (altEval_contDiff E k).comp (hA.prodMk hB)

theorem negpow_smul (m : ℕ) (z : ℂ) : ((-1 : ℤ) ^ m) • z = (-1 : ℂ) ^ m * z := by
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- (a) The integrand of `simplexPeriod (dω)`: `extDeriv` of the pulled-back form on the coordinate
frame is the alternating sum of the directional derivatives of the coefficient functions.
Generalises `extDeriv_pull` (k = 1: `∂_0 (cf 0) - ∂_1 (cf 1)` with `cf 0 = gfun 1`, `cf 1 = gfun 0`). -/
theorem extDeriv_pull_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (ω : E → E [⋀^Fin k]→L[ℝ] ℂ) (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (G : Param (k + 1) → E) (hG : ∀ r : ℕ, ContDiff ℝ r G) (t : Param (k + 1)) :
    extDeriv ω (G t) (fun i : Fin (k + 1) => fderiv ℝ G t (Pi.single i (1 : ℝ))) =
      ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val * fderiv ℝ (cf ω G i) t (Pi.single i (1 : ℝ)) := by
  have hω1 : ContDiff ℝ 1 ω := by exact_mod_cast hω 1
  have hG1 : ContDiff ℝ 1 G := by exact_mod_cast hG 1
  have hG2 : ContDiff ℝ 2 G := by exact_mod_cast hG 2
  have hωd : DifferentiableAt ℝ ω (G t) := hω1.differentiable one_ne_zero (G t)
  have hGd : DifferentiableAt ℝ G t := hG1.differentiable one_ne_zero t
  have hF : ContDiff ℝ 1 (fderiv ℝ G) := hG2.fderiv_right (m := 1) (le_of_eq one_add_one_eq_two)
  have hfd : DifferentiableAt ℝ (fderiv ℝ G) t := hF.differentiable one_ne_zero t
  have hαd : DifferentiableAt ℝ
      (fun y : Param (k + 1) => (ω (G y)).compContinuousLinearMap (fderiv ℝ G y)) t :=
    DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap (hωd.comp t hGd) hfd
  have hpb : extDeriv (fun y : Param (k + 1) =>
        (ω (G y)).compContinuousLinearMap (fderiv ℝ G y)) t =
      (extDeriv ω (G t)).compContinuousLinearMap (fderiv ℝ G t) :=
    extDeriv_pullback hωd hG2.contDiffAt (le_of_eq minSmoothness_of_isRCLikeNormedField)
  have hg : ∀ i : Fin (k + 1),
      (fun y : Param (k + 1) => (ω (G y)).compContinuousLinearMap (fderiv ℝ G y)
        (i.removeNth (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1))))) =
        cf ω G i :=
    fun i => funext fun y => rfl
  have h1 : extDeriv ω (G t) (fun i : Fin (k + 1) => fderiv ℝ G t (Pi.single i (1 : ℝ))) =
      extDeriv (fun y : Param (k + 1) => (ω (G y)).compContinuousLinearMap (fderiv ℝ G y)) t
        (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1))) :=
    (congrArg (fun M : Param (k + 1) [⋀^Fin (k + 1)]→L[ℝ] ℂ =>
      M (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1)))) hpb).symm
  exact h1.trans ((extDeriv_apply hαd _).trans (Finset.sum_congr rfl fun i _ =>
    (negpow_smul i.val _).trans
      (congrArg (fun F : Param (k + 1) → ℂ =>
        (-1 : ℂ) ^ i.val * fderiv ℝ F t (Pi.single i (1 : ℝ))) (hg i))))

/-- Column operations: an alternating map does not change when a fixed column (column 0) is
subtracted from the columns in a set `S` not containing 0. -/
theorem alt_col_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    (β : V [⋀^Fin (m + 1)]→L[ℝ] ℂ) (w : Fin (m + 1) → V) (S : Finset (Fin (m + 1)))
    (hS : (0 : Fin (m + 1)) ∉ S) :
    β (fun i => if i ∈ S then w i - w 0 else w i) = β w := by
  revert hS
  refine Finset.induction_on S ?_ ?_
  · intro _
    exact congrArg β (funext fun i => if_neg (Finset.notMem_empty i))
  · intro a S ha ih hS
    have h0S : (0 : Fin (m + 1)) ∉ S := fun h => hS (Finset.mem_insert_of_mem h)
    have ha0 : a ≠ 0 := fun h => hS (h ▸ Finset.mem_insert_self a S)
    have hfun : ∀ T : Finset (Fin (m + 1)), T = insert a S →
        (fun i : Fin (m + 1) => if i ∈ T then w i - w 0 else w i) =
          Function.update (fun i : Fin (m + 1) => if i ∈ S then w i - w 0 else w i) a
            (w a - w 0) := by
      intro T hT
      funext i
      have hmem : i ∈ T ↔ i = a ∨ i ∈ S := by
        rw [hT]
        exact Finset.mem_insert
      by_cases hia : i = a
      · rw [if_pos (hmem.mpr (Or.inl hia)), hia, Function.update_self]
      · have hu : Function.update (fun i : Fin (m + 1) => if i ∈ S then w i - w 0 else w i) a
            (w a - w 0) i = if i ∈ S then w i - w 0 else w i := Function.update_of_ne hia _ _
        rw [hu]
        by_cases hiS : i ∈ S
        · rw [if_pos (hmem.mpr (Or.inr hiS)), if_pos hiS]
        · rw [if_neg (fun h => (hmem.mp h).elim hia hiS), if_neg hiS]
    have h1 : Function.update (fun i : Fin (m + 1) => if i ∈ S then w i - w 0 else w i) a (w a) =
        (fun i : Fin (m + 1) => if i ∈ S then w i - w 0 else w i) := by
      funext i
      by_cases hia : i = a
      · rw [hia, Function.update_self]
        exact (if_neg ha).symm
      · exact Function.update_of_ne hia _ _
    have h2 : β (Function.update (fun i : Fin (m + 1) => if i ∈ S then w i - w 0 else w i) a
        (w 0)) = 0 := by
      have e1 : Function.update (fun i : Fin (m + 1) => if i ∈ S then w i - w 0 else w i) a
          (w 0) a = w 0 := Function.update_self _ _ _
      have e2 : Function.update (fun i : Fin (m + 1) => if i ∈ S then w i - w 0 else w i) a
          (w 0) 0 = w 0 := (Function.update_of_ne (Ne.symm ha0) _ _).trans (if_neg h0S)
      exact β.map_eq_zero_of_eq _ (e1.trans e2.symm) ha0
    rw [hfun _ rfl, ContinuousAlternatingMap.map_update_sub, h1, h2, sub_zero]
    exact ih h0S

/-- Column operations, instance-free form: if `w'` has the same column 0 as `w` and every other
column is the corresponding column of `w` minus column 0, then `β w' = β w`. -/
theorem alt_col_sub' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    (β : V [⋀^Fin (m + 1)]→L[ℝ] ℂ) (w w' : Fin (m + 1) → V) (h0 : w' 0 = w 0)
    (hs : ∀ l : Fin m, w' l.succ = w l.succ - w 0) : β w' = β w := by
  have key := alt_col_sub β w (Finset.univ.erase 0) (Finset.notMem_erase 0 Finset.univ)
  refine Eq.trans (congrArg β ?_) key
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · exact h0.trans (if_neg (Finset.notMem_erase 0 Finset.univ)).symm
  · exact (hs l).trans
      (if_pos (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero l, Finset.mem_univ _⟩)).symm

theorem alt_expand_aux {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (α : V [⋀^Fin k]→L[ℝ] ℂ) (lam : V →L[ℝ] ℝ) (e : Fin (k + 1) → V)
    (he : ∀ i, lam (e i) = 1)
    (f : V →L[ℝ] (V [⋀^Fin k]→L[ℝ] ℂ)) (hf : ∀ v : V, f v = lam v • α)
    (w' : Fin (k + 1) → V) (hw0 : w' 0 = e 0) (hws : ∀ l : Fin k, w' l.succ = e l.succ - e 0)
    (h1 : ContinuousAlternatingMap.alternatizeUncurryFin f w' =
      ContinuousAlternatingMap.alternatizeUncurryFin f e) :
    α (fun l : Fin k => e l.succ - e 0) =
      ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val * α (i.removeNth e) := by
  have h2 : ContinuousAlternatingMap.alternatizeUncurryFin f e =
      ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val * α (i.removeNth e) := by
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hf, he, one_smul]
    exact negpow_smul _ _
  have h3 : ContinuousAlternatingMap.alternatizeUncurryFin f w' =
      α (fun l : Fin k => e l.succ - e 0) := by
    have hz : ∀ l : Fin k, f (w' l.succ) = 0 := by
      intro l
      rw [hf, hws l, map_sub, he, he, sub_self]
      exact zero_smul ℝ α
    have hr : (0 : Fin (k + 1)).removeNth w' = fun l : Fin k => e l.succ - e 0 :=
      funext fun l => (congrArg w' (Fin.succAbove_zero_apply l)).trans (hws l)
    have h0 : f (w' 0) = α := by
      rw [hw0, hf, he, one_smul]
    have hsum : ∀ l : Fin k,
        ((-1 : ℤ) ^ (l.succ : Fin (k + 1)).val) • (f (w' l.succ)) ((l.succ).removeNth w') = 0 := by
      intro l
      rw [hz l]
      first
      | exact smul_zero _
      | simp
    have h00 : ((-1 : ℤ) ^ (0 : Fin (k + 1)).val) • (f (w' 0)) ((0 : Fin (k + 1)).removeNth w') =
        α (fun l : Fin k => e l.succ - e 0) := by
      rw [h0, hr]
      first
      | simp
      | (rw [Fin.val_zero, pow_zero, one_smul])
    exact (ContinuousAlternatingMap.alternatizeUncurryFin_apply f w').trans
      ((Fin.sum_univ_succ _).trans
        ((congrArg₂ (fun a b : ℂ => a + b) h00
          (Finset.sum_eq_zero fun l _ => hsum l)).trans (add_zero _)))
  exact h3.symm.trans (h1.trans h2)

/-- (b, slanted frame) Multilinear expansion: for an alternating k-linear `α` and a frame `e` of
k+1 vectors on which some linear functional is constantly 1,
`α (e_1 - e_0, …, e_k - e_0) = ∑ i, (-1)^i α (e with e_i removed)`.
(k = 2: `α(e1-e0, e2-e0) = α(e1,e2) - α(e0,e2) + α(e0,e1)`.) -/
theorem alt_expand {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (α : V [⋀^Fin k]→L[ℝ] ℂ) (lam : V →L[ℝ] ℝ) (e : Fin (k + 1) → V)
    (he : ∀ i, lam (e i) = 1) :
    α (fun l : Fin k => e l.succ - e 0) =
      ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val * α (i.removeNth e) :=
  alt_expand_aux α lam e he (lam.smulRight α) (fun _ => ContinuousLinearMap.smulRight_apply)
    (Fin.cons (α := fun _ => V) (e 0) (fun l : Fin k => e l.succ - e 0))
    (Fin.cons_zero _ _) (fun l => Fin.cons_succ _ _ l)
    (alt_col_sub' _ e _ (Fin.cons_zero _ _) (fun l => Fin.cons_succ _ _ l))

/-! ### 5. The periods of the faces through the coefficient functions -/

/-- Face `p.succ` (`u_p = 0`): the integrand is the coefficient function `cf p`. -/
theorem face_period_succ {n k : ℕ} (ω : AmbientForm (HSpace n) k)
    (s : Simplex (k + 1) (HSpace n)) (hs : IsSmoothSimplex s) (p : Fin (k + 1)) :
    simplexPeriod ω (simplexFace s p.succ) =
      ∫ v in stdSimplex k, cf ω (simplexExtension s) p (ins p 0 v) := by
  have hA : ∀ v : Param k, HasFDerivAt (fun v : Param k => ins p 0 v) (insL p 0) v := by
    intro v
    rw [flat_fun_eq p]
    exact (insL p 0).hasFDerivAt
  have hAs : ∀ r : ℕ, ContDiff ℝ r (fun v : Param k => ins p 0 v) := by
    intro r
    rw [flat_fun_eq p]
    exact (insL p 0).contDiff
  refine (face_period_gen ω s hs p.succ (fun v : Param k => ins p 0 v) (insL p 0) hA hAs
    (fun t => faceSucc_param p t)).trans ?_
  refine setIntegral_congr_fun (paramSimplex_isClosed k).measurableSet (fun v _ => ?_)
  exact congrArg (fun fr : Fin k → Param (k + 1) =>
    ω (simplexExtension s (ins p 0 v))
      (fun l : Fin k => fderiv ℝ (simplexExtension s) (ins p 0 v) (fr l)))
    (funext fun l => insL_zero_single p l)

/-- Face 0 (slanted): the integrand is the alternating sum of all coefficient functions. -/
theorem face_period_zero {n k : ℕ} (ω : AmbientForm (HSpace n) k)
    (s : Simplex (k + 1) (HSpace n)) (hs : IsSmoothSimplex s) :
    simplexPeriod ω (simplexFace s 0) =
      ∫ v in stdSimplex k, ∑ i : Fin (k + 1),
        (-1 : ℂ) ^ i.val * cf ω (simplexExtension s) i (ins 0 (1 - ∑ j, v j) v) := by
  have hA : ∀ v : Param k,
      HasFDerivAt (fun v : Param k => ins (0 : Fin (k + 1)) (1 - ∑ j, v j) v)
        (insL (0 : Fin (k + 1)) (-sumL k)) v := by
    intro v
    rw [slant_fun_eq k]
    exact (insL (0 : Fin (k + 1)) (-sumL k)).hasFDerivAt.const_add _
  have hAs : ∀ r : ℕ, ContDiff ℝ r (fun v : Param k => ins (0 : Fin (k + 1)) (1 - ∑ j, v j) v) := by
    intro r
    rw [slant_fun_eq k]
    exact contDiff_const.add (insL (0 : Fin (k + 1)) (-sumL k)).contDiff
  refine (face_period_gen ω s hs 0 (fun v : Param k => ins (0 : Fin (k + 1)) (1 - ∑ j, v j) v)
    (insL (0 : Fin (k + 1)) (-sumL k)) hA hAs (fun t => face0_param t)).trans ?_
  refine setIntegral_congr_fun (paramSimplex_isClosed k).measurableSet (fun v _ => ?_)
  have h1 : ω (simplexExtension s (ins 0 (1 - ∑ j, v j) v))
        (fun l : Fin k => fderiv ℝ (simplexExtension s) (ins 0 (1 - ∑ j, v j) v)
          (insL (0 : Fin (k + 1)) (-sumL k) (Pi.single l (1 : ℝ)))) =
      ω (simplexExtension s (ins 0 (1 - ∑ j, v j) v))
        (fun l : Fin k => fderiv ℝ (simplexExtension s) (ins 0 (1 - ∑ j, v j) v)
          ((Pi.single l.succ (1 : ℝ) : Param (k + 1)) - Pi.single (0 : Fin (k + 1)) (1 : ℝ))) :=
    congrArg (fun fr : Fin k → Param (k + 1) =>
      ω (simplexExtension s (ins 0 (1 - ∑ j, v j) v))
        (fun l : Fin k => fderiv ℝ (simplexExtension s) (ins 0 (1 - ∑ j, v j) v) (fr l)))
      (funext fun l => insL_slant_single l)
  exact h1.trans (alt_expand
    ((ω (simplexExtension s (ins 0 (1 - ∑ j, v j) v))).compContinuousLinearMap
      (fderiv ℝ (simplexExtension s) (ins 0 (1 - ∑ j, v j) v)))
    (sumL (k + 1)) (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1)))
    (fun i => sumL_single (k + 1) i))

/-! ### 6. Assembly: Stokes for one smooth (k+1)-simplex and for chains, given the divergence identity -/

/-- The analytic hypothesis: the divergence identity on the parameter simplex, in exactly the form
of `simplex_divergence` in stokes-param.lean (values in ℂ). It is discharged by
`fun p g hg => simplex_divergence p g hg`. -/
def DivHyp (k : ℕ) : Prop :=
  ∀ (p : Fin (k + 1)) (g : Param (k + 1) → ℂ), ContDiff ℝ 1 g →
    ∫ u in stdSimplex (k + 1), fderiv ℝ g u (Pi.single p (1 : ℝ)) =
      (∫ v in stdSimplex k, g (ins 0 (1 - ∑ i, v i) v)) - ∫ v in stdSimplex k, g (ins p 0 v)

/-- (d) Stokes for one smooth (k+1)-simplex, all k, given the divergence identity. -/
theorem stokes_simplex_of_div {n k : ℕ} (hdiv : DivHyp k) (ω : AmbientForm (HSpace n) k)
    (hω : ∀ r : ℕ, ContDiff ℝ r ω) (s : Simplex (k + 1) (HSpace n)) (hs : IsSmoothSimplex s) :
    (∑ i : Fin (k + 2), (((-1 : ℚ) ^ i.val : ℚ) : ℂ) * simplexPeriod ω (simplexFace s i)) =
      simplexPeriod (fun x => extDeriv ω x) s := by
  obtain ⟨hGr, -⟩ := simplexExtension_spec hs
  have hc : ∀ i : Fin (k + 1), ContDiff ℝ 1 (cf ω (simplexExtension s) i) :=
    fun i => cf_contDiff ω hω _ hGr i
  have hK1 : IsCompact (stdSimplex (k + 1)) := paramSimplex_isCompact (k + 1)
  have hK : IsCompact (stdSimplex k) := paramSimplex_isCompact k
  -- the dω side
  have hI : simplexPeriod (fun x => extDeriv ω x) s =
      ∫ t in stdSimplex (k + 1), ∑ i : Fin (k + 1),
        (-1 : ℂ) ^ i.val * fderiv ℝ (cf ω (simplexExtension s) i) t (Pi.single i (1 : ℝ)) :=
    congrArg (fun F : Param (k + 1) → ℂ => ∫ t in stdSimplex (k + 1), F t)
      (funext fun t => extDeriv_pull_gen ω hω (simplexExtension s) hGr t)
  have hint1 : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
      Integrable (fun t : Param (k + 1) =>
        (-1 : ℂ) ^ i.val * fderiv ℝ (cf ω (simplexExtension s) i) t (Pi.single i (1 : ℝ)))
        ((volume : Measure (Param (k + 1))).restrict (stdSimplex (k + 1))) := by
    intro i _
    have hcont : Continuous (fun t : Param (k + 1) =>
        (-1 : ℂ) ^ i.val * fderiv ℝ (cf ω (simplexExtension s) i) t (Pi.single i (1 : ℝ))) :=
      continuous_const.mul (((hc i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact hcont.continuousOn.integrableOn_compact hK1
  have hD : simplexPeriod (fun x => extDeriv ω x) s =
      ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val *
        ((∫ v in stdSimplex k, cf ω (simplexExtension s) i (ins 0 (1 - ∑ j, v j) v)) -
          ∫ v in stdSimplex k, cf ω (simplexExtension s) i (ins i 0 v)) := by
    refine hI.trans ((integral_finsetSum _ hint1).trans (Finset.sum_congr rfl fun i _ => ?_))
    refine (integral_const_mul _ _).trans ?_
    exact congrArg (fun z : ℂ => (-1 : ℂ) ^ i.val * z)
      (hdiv i (cf ω (simplexExtension s) i) (hc i))
  -- the faces
  have hint0 : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
      Integrable (fun v : Param k =>
        (-1 : ℂ) ^ i.val * cf ω (simplexExtension s) i (ins 0 (1 - ∑ j, v j) v))
        ((volume : Measure (Param k)).restrict (stdSimplex k)) := by
    intro i _
    have hcont : Continuous (fun v : Param k =>
        (-1 : ℂ) ^ i.val * cf ω (simplexExtension s) i (ins 0 (1 - ∑ j, v j) v)) :=
      continuous_const.mul ((hc i).continuous.comp (slant_continuous k))
    exact hcont.continuousOn.integrableOn_compact hK
  have hF0 : simplexPeriod ω (simplexFace s 0) =
      ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val *
        ∫ v in stdSimplex k, cf ω (simplexExtension s) i (ins 0 (1 - ∑ j, v j) v) := by
    refine (face_period_zero ω s hs).trans
      ((integral_finsetSum _ hint0).trans (Finset.sum_congr rfl fun i _ => ?_))
    exact integral_const_mul _ _
  have hFs : ∀ p : Fin (k + 1), simplexPeriod ω (simplexFace s p.succ) =
      ∫ v in stdSimplex k, cf ω (simplexExtension s) p (ins p 0 v) :=
    fun p => face_period_succ ω s hs p
  have hq : ∀ m : ℕ, (((-1 : ℚ) ^ m : ℚ) : ℂ) = (-1 : ℂ) ^ m := by
    intro m
    simp
  have e0 : (((-1 : ℚ) ^ (0 : Fin (k + 2)).val : ℚ) : ℂ) * simplexPeriod ω (simplexFace s 0) =
      ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val *
        ∫ v in stdSimplex k, cf ω (simplexExtension s) i (ins 0 (1 - ∑ j, v j) v) := by
    have hz : (((-1 : ℚ) ^ (0 : Fin (k + 2)).val : ℚ) : ℂ) = 1 := by
      rw [hq]
      simp
    rw [hz, one_mul, hF0]
  have e2 : (∑ p : Fin (k + 1),
        (((-1 : ℚ) ^ (p.succ).val : ℚ) : ℂ) * simplexPeriod ω (simplexFace s p.succ)) =
      -∑ p : Fin (k + 1), (-1 : ℂ) ^ p.val *
        ∫ v in stdSimplex k, cf ω (simplexExtension s) p (ins p 0 v) := by
    have hterm : ∀ p : Fin (k + 1),
        (((-1 : ℚ) ^ (p.succ).val : ℚ) : ℂ) * simplexPeriod ω (simplexFace s p.succ) =
          -((-1 : ℂ) ^ p.val *
            ∫ v in stdSimplex k, cf ω (simplexExtension s) p (ins p 0 v)) := by
      intro p
      rw [hFs p, hq, Fin.val_succ, pow_succ]
      ring
    exact (Finset.sum_congr rfl fun p _ => hterm p).trans (Finset.sum_neg_distrib ..)
  have hsplit : (∑ i : Fin (k + 2),
        (((-1 : ℚ) ^ i.val : ℚ) : ℂ) * simplexPeriod ω (simplexFace s i)) =
      (((-1 : ℚ) ^ (0 : Fin (k + 2)).val : ℚ) : ℂ) * simplexPeriod ω (simplexFace s 0) +
        ∑ p : Fin (k + 1),
          (((-1 : ℚ) ^ (p.succ).val : ℚ) : ℂ) * simplexPeriod ω (simplexFace s p.succ) :=
    Fin.sum_univ_succ _
  have hfinal : (∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val *
        ∫ v in stdSimplex k, cf ω (simplexExtension s) i (ins 0 (1 - ∑ j, v j) v)) +
      -(∑ p : Fin (k + 1), (-1 : ℂ) ^ p.val *
        ∫ v in stdSimplex k, cf ω (simplexExtension s) p (ins p 0 v)) =
      simplexPeriod (fun x => extDeriv ω x) s := by
    rw [hD]
    exact (sub_eq_add_neg _ _).symm.trans
      ((Finset.sum_sub_distrib ..).symm.trans
        (Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm))
  exact hsplit.trans ((congrArg₂ (fun a b : ℂ => a + b) e0 e2).trans hfinal)

/-- Stokes for one smooth (k+1)-simplex with a rational coefficient. -/
theorem period_boundary_of_div_single {n k : ℕ} (hdiv : DivHyp k) (ω : AmbientForm (HSpace n) k)
    (hω : ∀ r : ℕ, ContDiff ℝ r ω) (s : Simplex (k + 1) (HSpace n)) (hs : IsSmoothSimplex s)
    (q : ℚ) :
    period ω (boundary k (Finsupp.single s q)) =
      period (fun x => extDeriv ω x) (Finsupp.single s q) := by
  have key : period ω (∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val)) =
      ∑ i : Fin (k + 2), (((-1 : ℚ) ^ i.val : ℚ) : ℂ) * simplexPeriod ω (simplexFace s i) := by
    rw [period_finsum]
    exact Finset.sum_congr rfl (fun i _ => period_single ω _ _)
  calc period ω (boundary k (Finsupp.single s q))
      = (q : ℂ) * period ω
          (∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val)) := by
        rw [boundary_single, period_smul]
    _ = (q : ℂ) * simplexPeriod (fun x => extDeriv ω x) s :=
        congrArg (fun z : ℂ => (q : ℂ) * z) (key.trans (stokes_simplex_of_div hdiv ω hω s hs))
    _ = period (fun x => extDeriv ω x) (Finsupp.single s q) := (period_single _ s q).symm

/-- Stokes in every degree, sign +, given the divergence identity `DivHyp k`: for a smooth k-form ω
on the ambient space and a smooth (k+1)-chain b, the period of ω on the boundary of b is the period
of dω on b. -/
theorem period_boundary_of_div {n k : ℕ} (hdiv : DivHyp k) (ω : AmbientForm (HSpace n) k)
    (hω : ∀ r : ℕ, ContDiff ℝ r ω) (b : Chain (k + 1) (HSpace n)) (hb : IsSmoothChain b) :
    period ω (boundary k b) = period (fun x => extDeriv ω x) b := by
  classical
  have hsum : b = ∑ s ∈ b.support, Finsupp.single s (b s) := (Finsupp.sum_single b).symm
  rw [hsum, map_sum, period_finsum, period_finsum]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  exact period_boundary_of_div_single hdiv ω hω s (hb s (Finsupp.mem_support_iff.mp hs)) (b s)

/-- Sanity check: at k = 1 the general statement is literally the statement of the checked
`stokes1_simplex` of stokes-s1.lean (plus the hypothesis). -/
example {n : ℕ} (hdiv : DivHyp 1) (ω : AmbientForm (HSpace n) 1) (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (s : Simplex (1 + 1) (HSpace n)) (hs : IsSmoothSimplex s) :
    (∑ i : Fin (1 + 2), (((-1 : ℚ) ^ i.val : ℚ) : ℂ) * simplexPeriod ω (simplexFace s i)) =
      simplexPeriod (fun x => extDeriv ω x) s :=
  stokes_simplex_of_div hdiv ω hω s hs

/-- Sanity check: at k = 1 the chain statement is literally that of `period_boundary_deg1`. -/
example {n : ℕ} (hdiv : DivHyp 1) (ω : AmbientForm (HSpace n) 1) (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (b : Chain (1 + 1) (HSpace n)) (hb : IsSmoothChain b) :
    period ω (boundary 1 b) = period (fun x => extDeriv ω x) b :=
  period_boundary_of_div hdiv ω hω b hb

/-- The divergence identity holds in every degree (`simplex_divergence`, copied from
stokes-param.lean). -/
theorem divHyp_all (k : ℕ) : DivHyp k := fun p g hg => simplex_divergence p g hg

/-- Stokes for one smooth (k+1)-simplex, all k, no hypothesis. -/
theorem stokes_simplex {n k : ℕ} (ω : AmbientForm (HSpace n) k)
    (hω : ∀ r : ℕ, ContDiff ℝ r ω) (s : Simplex (k + 1) (HSpace n)) (hs : IsSmoothSimplex s) :
    (∑ i : Fin (k + 2), (((-1 : ℚ) ^ i.val : ℚ) : ℂ) * simplexPeriod ω (simplexFace s i)) =
      simplexPeriod (fun x => extDeriv ω x) s :=
  stokes_simplex_of_div (divHyp_all k) ω hω s hs

/-- STOKES IN EVERY DEGREE, sign +, no hypothesis: for a smooth k-form ω on the ambient space and
a smooth (k+1)-chain b, the period of ω on the boundary of b is the period of dω on b. -/
theorem period_boundary {n k : ℕ} (ω : AmbientForm (HSpace n) k)
    (hω : ∀ r : ℕ, ContDiff ℝ r ω) (b : Chain (k + 1) (HSpace n)) (hb : IsSmoothChain b) :
    period ω (boundary k b) = period (fun x => extDeriv ω x) b :=
  period_boundary_of_div (divHyp_all k) ω hω b hb

end StokesGen

end OMA.S_wp_hodge_conjecture

#print axioms OMA.S_wp_hodge_conjecture.period_boundary
#print axioms OMA.S_wp_hodge_conjecture.stokes_simplex
#print axioms OMA.S_wp_hodge_conjecture.period_boundary_of_div
#print axioms OMA.S_wp_hodge_conjecture.stokes_simplex_of_div
#print axioms OMA.S_wp_hodge_conjecture.simplexIntegrand_congr
#print axioms OMA.S_wp_hodge_conjecture.face_period_zero
#print axioms OMA.S_wp_hodge_conjecture.face_period_succ
#print axioms OMA.S_wp_hodge_conjecture.extDeriv_pull_gen
#print axioms OMA.S_wp_hodge_conjecture.alt_expand
