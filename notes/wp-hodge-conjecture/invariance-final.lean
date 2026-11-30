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
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Abel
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


/-! ## Stokes S0 (hodge-lean): `period` of a smooth 0-form on the boundary of a smooth 1-chain.

Conventions of statement.lean, as used below:
* a 1-simplex s has barycentric points t ∈ stdSimplex ℝ (Fin 2); its affine coordinate is u = t 1
  (`simplexExtension s` evaluated at `fun i => t.val i.succ`); vertex 0 of Fin 2 is u = 0, vertex 1 is u = 1;
* `simplexFace s i` precomposes with `stdSimplex.map i.succAbove`; face 0 skips vertex 0, so it is the point
  vertex 1 (u = 1); face 1 is the point vertex 0 (u = 0); `boundary 0 (single s 1) = face 0 - face 1`;
* the period of a 0-form on a 0-simplex is its value at the point (the measure on `Fin 0 → ℝ` is a Dirac mass).
Result: period ω (∂b) = period (dω) b with sign +, i.e. the fundamental theorem of calculus. -/

section Stokes0

section Bary
theorem baryZero_eq (t t' : BarySimplex 0) : t = t' := by
  haveI : Subsingleton (Fin (0 + 1)) :=
    ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact Subsingleton.elim t t'
end Bary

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

/-- The period of a 0-form on a 0-simplex is the value at its point. -/
theorem simplexPeriod_deg0 {n : ℕ} (ω : AmbientForm (HSpace n) 0) (p : Simplex 0 (HSpace n))
    (t0 : BarySimplex 0) : simplexPeriod ω p = ω (p t0) (fun i => i.elim0) := by
  have hs : IsSmoothSimplex p :=
    ⟨fun _ => p t0, fun _ => contDiff_const, fun t => by rw [baryZero_eq t t0]⟩
  obtain ⟨-, hG⟩ := simplexExtension_spec hs
  have hconst : ∀ x : Param 0, simplexExtension p x = p t0 := by
    intro x
    have hx : x = (fun i => t0.val i.succ) := Subsingleton.elim _ _
    rw [hx, hG t0]
  have huniv : stdSimplex 0 = Set.univ :=
    Set.eq_univ_of_forall (fun u => ⟨fun i => i.elim0, by simp⟩)
  have hF : ∀ t : Param 0, ω (simplexExtension p t)
      (fun i => fderiv ℝ (simplexExtension p) t (Pi.single i (1 : ℝ))) =
        ω (p t0) (fun i => i.elim0) := by
    intro t
    rw [hconst t]
    exact congrArg (fun v => ω (p t0) v) (Subsingleton.elim _ _)
  have hvol : (volume : Measure (Param 0)).real Set.univ = 1 := by
    rw [MeasureTheory.volume_pi, Measure.pi_of_empty]
    simp
  unfold simplexPeriod
  simp only [huniv, Measure.restrict_univ, hF, integral_const]
  rw [hvol, one_smul]

/-- The affine 1-simplex `stdSimplex 1 ⊆ Fin 1 → ℝ` integrates like the interval [0, 1]. -/
theorem integral_param1 (F : Param 1 → ℂ) :
    ∫ t in stdSimplex 1, F t = ∫ u in (0 : ℝ)..1, F (fun _ => u) := by
  have hφ : ∀ (u : ℝ) (i : Fin 1), (MeasurableEquiv.funUnique (Fin 1) ℝ).symm u i = u := by
    intro u i
    rw [Subsingleton.elim i default]
    exact (MeasurableEquiv.funUnique (Fin 1) ℝ).apply_symm_apply u
  have hsymm : ∀ u : ℝ, (MeasurableEquiv.funUnique (Fin 1) ℝ).symm u = fun _ => u :=
    fun u => funext (hφ u)
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' stdSimplex 1 = Set.Icc 0 1 := by
    ext u
    simp only [Set.mem_preimage, hsymm, Set.mem_Icc]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0 0, by simpa using h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨fun _ => h0, by simpa using h1⟩
  have hmp := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding F (stdSimplex 1)
  refine hmp.symm.trans ?_
  rw [hpre, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  simp only [hsymm]

/-- The exterior derivative of a 0-form, on one tangent vector. -/
theorem extDeriv_deg0 {n : ℕ} (ω : AmbientForm (HSpace n) 0) (x : HSpace n)
    (hx : DifferentiableAt ℝ ω x) (v : Fin (0 + 1) → HSpace n) :
    extDeriv ω x v = fderiv ℝ (fun y => ω y (fun i => i.elim0)) x (v 0) := by
  rw [extDeriv_apply hx]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero,
    pow_zero, one_smul]
  have hrm : Fin.removeNth 0 v = (fun i => i.elim0) := Subsingleton.elim _ _
  rw [hrm]

/-- FTC for one smooth 1-simplex. -/
theorem simplexPeriod_extDeriv_deg1 {n : ℕ} (ω : AmbientForm (HSpace n) 0)
    (hω : ∀ r : ℕ, ContDiff ℝ r ω) (s : Simplex (0 + 1) (HSpace n)) (hs : IsSmoothSimplex s) :
    simplexPeriod (fun x => extDeriv ω x) s =
      ω (simplexExtension s (fun _ => 1)) (fun i => i.elim0) -
        ω (simplexExtension s (fun _ => 0)) (fun i => i.elim0) := by
  obtain ⟨hGr, -⟩ := simplexExtension_spec hs
  have hΦ : ∀ r : ℕ, ContDiff ℝ r (fun x => ω x (fun i : Fin 0 => (i.elim0 : HSpace n))) :=
    fun r => (hω r).continuousLinearMap_comp
      (ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ (fun i : Fin 0 => (i.elim0 : HSpace n)))
  have hdiffω : ∀ x, DifferentiableAt ℝ ω x := fun x => (hω 1).differentiable (by norm_num) x
  have hps : ∀ j : Fin (0 + 1), (Pi.single j (1 : ℝ) : Fin (0 + 1) → ℝ) = fun _ => 1 := by
    intro j
    funext i
    have hi : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    rw [hi, Pi.single_eq_same]
  have hI : ∀ t : Param (0 + 1), extDeriv ω (simplexExtension s t)
      (fun i => fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ))) =
        fderiv ℝ (fun x => ω x (fun i : Fin 0 => (i.elim0 : HSpace n))) (simplexExtension s t)
          (fderiv ℝ (simplexExtension s) t (fun _ => 1)) := by
    intro t
    rw [extDeriv_deg0 ω _ (hdiffω _), hps]
  unfold simplexPeriod
  simp only [hI]
  refine (integral_param1 (fun t => fderiv ℝ (fun x => ω x (fun i : Fin 0 => (i.elim0 : HSpace n)))
    (simplexExtension s t) (fderiv ℝ (simplexExtension s) t (fun _ => 1)))).trans ?_
  have hc0 : Continuous (fun u : ℝ => (fun _ : Fin 1 => u)) := continuous_pi (fun _ => continuous_id)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => ω (simplexExtension s (fun _ => u)) (fun i : Fin 0 => (i.elim0 : HSpace n)))
        (fderiv ℝ (fun x => ω x (fun i : Fin 0 => (i.elim0 : HSpace n)))
          (simplexExtension s (fun _ => u)) (fderiv ℝ (simplexExtension s) (fun _ => u) (fun _ => 1))) u := by
    intro u _
    have hc : HasDerivAt (fun u : ℝ => (fun _ : Fin 1 => u)) (fun _ => (1 : ℝ)) u :=
      hasDerivAt_pi.mpr (fun _ => hasDerivAt_id' u)
    have hG : HasFDerivAt (simplexExtension s) (fderiv ℝ (simplexExtension s) (fun _ => u))
        (fun _ => u) := ((hGr 1).differentiable (by norm_num) _).hasFDerivAt
    have hΦ' : HasFDerivAt (fun x => ω x (fun i : Fin 0 => (i.elim0 : HSpace n)))
        (fderiv ℝ (fun x => ω x (fun i : Fin 0 => (i.elim0 : HSpace n))) (simplexExtension s (fun _ => u)))
        (simplexExtension s (fun _ => u)) := ((hΦ 1).differentiable (by norm_num) _).hasFDerivAt
    exact (hΦ'.comp _ hG).comp_hasDerivAt u hc
  have hcont : Continuous (fun u : ℝ => fderiv ℝ (fun x => ω x (fun i : Fin 0 => (i.elim0 : HSpace n)))
      (simplexExtension s (fun _ => u)) (fderiv ℝ (simplexExtension s) (fun _ => u) (fun _ => 1))) :=
    (((hΦ 1).continuous_fderiv (by norm_num)).comp ((hGr 1).continuous.comp hc0)).clm_apply
      ((((hGr 1).continuous_fderiv (by norm_num)).comp hc0).clm_apply continuous_const)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)

/-- S0 for one simplex. -/
theorem period_boundary_deg0_single {n : ℕ} (ω : AmbientForm (HSpace n) 0)
    (hω : ∀ r : ℕ, ContDiff ℝ r ω) (s : Simplex (0 + 1) (HSpace n)) (hs : IsSmoothSimplex s)
    (q : ℚ) :
    period ω (boundary 0 (Finsupp.single s q)) =
      period (fun x => extDeriv ω x) (Finsupp.single s q) := by
  obtain ⟨-, hG⟩ := simplexExtension_spec hs
  let t0 : BarySimplex 0 := _root_.stdSimplex.vertex (0 : Fin (0 + 1))
  have hface : ∀ i : Fin (0 + 2),
      simplexFace s i t0 = s (_root_.stdSimplex.vertex (i.succAbove 0)) :=
    fun i => congrArg (fun p => s p) (_root_.stdSimplex.map_vertex (S := ℝ) i.succAbove (0 : Fin (0 + 1)))
  have hv : ∀ j : Fin (0 + 2), s (_root_.stdSimplex.vertex j) =
      simplexExtension s (fun i => (Pi.single j (1 : ℝ) : Fin (0 + 2) → ℝ) i.succ) :=
    fun j => (hG _).symm
  have hdec : ∀ (i : Fin (0 + 2)) (k : Fin (0 + 1)), (k.succ = i.succAbove 0 ↔ i = 0) := by decide
  have hpt : ∀ i : Fin (0 + 2),
      (fun k : Fin (0 + 1) => (Pi.single (i.succAbove 0) (1 : ℝ) : Fin (0 + 2) → ℝ) k.succ) =
        fun _ => if i = 0 then 1 else 0 := by
    intro i
    funext k
    rw [Pi.single_apply]
    exact if_congr (hdec i k) rfl rfl
  have key : ∀ i : Fin (0 + 2),
      period ω (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val)) =
        (((-1 : ℚ) ^ i.val : ℚ) : ℂ) *
          ω (simplexExtension s (fun _ => if i = 0 then 1 else 0)) (fun i => i.elim0) := by
    intro i
    rw [period_single, simplexPeriod_deg0 ω _ t0, hface, hv, hpt]
  rw [boundary_single, period_smul, period_single, simplexPeriod_extDeriv_deg1 ω hω s hs,
    period_finsum]
  simp only [key]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    if_pos rfl, if_neg (Fin.succ_ne_zero 0)]
  simp only [Fin.val_zero, Fin.val_succ, zero_add, pow_zero, pow_one]
  push_cast
  ring

/-- S0 (PLAN2.md C): Stokes in degree 0, sign +. -/
theorem period_boundary_deg0 {n : ℕ} (ω : AmbientForm (HSpace n) 0) (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (b : Chain 1 (HSpace n)) (hb : IsSmoothChain b) :
    period ω (boundary 0 b) = period (fun x => extDeriv ω x) b := by
  classical
  have hsum : b = ∑ s ∈ b.support, Finsupp.single s (b s) := (Finsupp.sum_single b).symm
  rw [hsum, map_sum, period_finsum, period_finsum]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  exact period_boundary_deg0_single ω hω s (hb s (Finsupp.mem_support_iff.mp hs)) (b s)

end Stokes0

/-! ## Stokes S1 (hodge-stokes1): `period` of a smooth 1-form on the boundary of a smooth 2-chain.

Conventions of statement.lean, as used below:
* a 2-simplex s has barycentric points t ∈ stdSimplex ℝ (Fin 3); its affine coordinates are
  (u0, u1) = (t 1, t 2) (`simplexExtension s` evaluated at `fun i => t.val i.succ`);
* `simplexFace s i` precomposes with `stdSimplex.map i.succAbove`. For a 1-simplex point with affine
  coordinate u (barycentric (1 - u, u)):
    face 0 is the slanted edge  (u0, u1) = (1 - u, u),
    face 1 is the edge u0 = 0   (u0, u1) = (0, u),
    face 2 is the edge u1 = 0   (u0, u1) = (u, 0);
  `boundary 1 (single s 1) = face 0 - face 1 + face 2`;
* the period of a 2-form η on s is the integral over {u0, u1 ≥ 0, u0 + u1 ≤ 1} of η(∂G/∂u0, ∂G/∂u1).
Result: period ω (∂b) = period (dω) b with sign +. Route: pull ω back to the parameter plane
(`extDeriv_pullback`), Green on the triangle by Fubini + the fundamental theorem of calculus on
each slice, and the three edge integrals read off the faces. -/

noncomputable section Stokes1

/-! ### A. The triangle in ℝ × ℝ: Fubini and the fundamental theorem on slices -/

def Tri : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem mem_tri {x y : ℝ} : (x, y) ∈ Tri ↔ 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 := Iff.rfl

theorem tri_isClosed : IsClosed Tri := by
  have h1 : IsClosed {p : ℝ × ℝ | (0:ℝ) ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | (0:ℝ) ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h3 : IsClosed {p : ℝ × ℝ | p.1 + p.2 ≤ (1:ℝ)} :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  have hT : Tri = {p : ℝ × ℝ | (0:ℝ) ≤ p.1} ∩
      ({p : ℝ × ℝ | (0:ℝ) ≤ p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ (1:ℝ)}) := by
    ext p
    exact Iff.rfl
  rw [hT]
  exact h1.inter (h2.inter h3)

theorem tri_measurable : MeasurableSet Tri := tri_isClosed.measurableSet

theorem tri_compact : IsCompact Tri := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1)).prod (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1)))
    tri_isClosed ?_
  rintro ⟨x, y⟩ hp
  obtain ⟨h1, h2, h3⟩ := mem_tri.mp hp
  exact Set.mk_mem_prod ⟨h1, by linarith⟩ ⟨h2, by linarith⟩

theorem tri_integrableOn (F : ℝ × ℝ → ℂ) (hF : Continuous F) : IntegrableOn F Tri :=
  hF.continuousOn.integrableOn_compact tri_compact

/-- Fubini on the triangle, inner variable x. -/
theorem tri_fubini_x (F : ℝ × ℝ → ℂ) (hF : Continuous F) :
    (∫ p in Tri, F p) = ∫ y in Set.Icc (0:ℝ) 1, ∫ x in Set.Icc (0:ℝ) (1 - y), F (x, y) := by
  have hint : Integrable (Tri.indicator F) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (tri_integrableOn F hF).integrable_indicator tri_measurable
  have h3 : ∀ y : ℝ, (∫ x, Tri.indicator F (x, y)) =
      (Set.Icc (0:ℝ) 1).indicator (fun y => ∫ x in Set.Icc (0:ℝ) (1 - y), F (x, y)) y := by
    intro y
    by_cases hy : y ∈ Set.Icc (0:ℝ) 1
    · rw [Set.indicator_of_mem hy]
      have hfun : (fun x : ℝ => Tri.indicator F (x, y)) =
          (Set.Icc (0:ℝ) (1 - y)).indicator (fun x => F (x, y)) := by
        funext x
        by_cases hx : x ∈ Set.Icc (0:ℝ) (1 - y)
        · have hm : (x, y) ∈ Tri := mem_tri.mpr ⟨hx.1, hy.1, by linarith [hx.2]⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hx]
        · have hm : (x, y) ∉ Tri := by
            intro h
            obtain ⟨a, b, c⟩ := mem_tri.mp h
            exact hx ⟨a, by linarith⟩
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hx]
      exact (congrArg (fun f : ℝ → ℂ => ∫ x, f x) hfun).trans (integral_indicator measurableSet_Icc)
    · rw [Set.indicator_of_notMem hy]
      have hfun : (fun x : ℝ => Tri.indicator F (x, y)) = fun _ => (0:ℂ) := by
        funext x
        refine Set.indicator_of_notMem (fun h => ?_) F
        obtain ⟨a, b, c⟩ := mem_tri.mp h
        exact hy ⟨b, by linarith⟩
      rw [hfun]
      simp
  calc (∫ p in Tri, F p)
      = ∫ p, Tri.indicator F p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
        (integral_indicator tri_measurable).symm
    _ = ∫ y, ∫ x, Tri.indicator F (x, y) := integral_prod_symm (Tri.indicator F) hint
    _ = ∫ y, (Set.Icc (0:ℝ) 1).indicator (fun y => ∫ x in Set.Icc (0:ℝ) (1 - y), F (x, y)) y :=
        congrArg (fun f : ℝ → ℂ => ∫ y, f y) (funext h3)
    _ = ∫ y in Set.Icc (0:ℝ) 1, ∫ x in Set.Icc (0:ℝ) (1 - y), F (x, y) :=
        integral_indicator measurableSet_Icc

/-- Fubini on the triangle, inner variable y. -/
theorem tri_fubini_y (F : ℝ × ℝ → ℂ) (hF : Continuous F) :
    (∫ p in Tri, F p) = ∫ x in Set.Icc (0:ℝ) 1, ∫ y in Set.Icc (0:ℝ) (1 - x), F (x, y) := by
  have hint : Integrable (Tri.indicator F) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (tri_integrableOn F hF).integrable_indicator tri_measurable
  have h3 : ∀ x : ℝ, (∫ y, Tri.indicator F (x, y)) =
      (Set.Icc (0:ℝ) 1).indicator (fun x => ∫ y in Set.Icc (0:ℝ) (1 - x), F (x, y)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0:ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hfun : (fun y : ℝ => Tri.indicator F (x, y)) =
          (Set.Icc (0:ℝ) (1 - x)).indicator (fun y => F (x, y)) := by
        funext y
        by_cases hy : y ∈ Set.Icc (0:ℝ) (1 - x)
        · have hm : (x, y) ∈ Tri := mem_tri.mpr ⟨hx.1, hy.1, by linarith [hy.2]⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hy]
        · have hm : (x, y) ∉ Tri := by
            intro h
            obtain ⟨a, b, c⟩ := mem_tri.mp h
            exact hy ⟨b, by linarith⟩
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hy]
      exact (congrArg (fun f : ℝ → ℂ => ∫ y, f y) hfun).trans (integral_indicator measurableSet_Icc)
    · rw [Set.indicator_of_notMem hx]
      have hfun : (fun y : ℝ => Tri.indicator F (x, y)) = fun _ => (0:ℂ) := by
        funext y
        refine Set.indicator_of_notMem (fun h => ?_) F
        obtain ⟨a, b, c⟩ := mem_tri.mp h
        exact hx ⟨a, by linarith⟩
      rw [hfun]
      simp
  calc (∫ p in Tri, F p)
      = ∫ p, Tri.indicator F p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
        (integral_indicator tri_measurable).symm
    _ = ∫ x, ∫ y, Tri.indicator F (x, y) := integral_prod (Tri.indicator F) hint
    _ = ∫ x, (Set.Icc (0:ℝ) 1).indicator (fun x => ∫ y in Set.Icc (0:ℝ) (1 - x), F (x, y)) x :=
        congrArg (fun f : ℝ → ℂ => ∫ x, f x) (funext h3)
    _ = ∫ x in Set.Icc (0:ℝ) 1, ∫ y in Set.Icc (0:ℝ) (1 - x), F (x, y) :=
        integral_indicator measurableSet_Icc

/-- Integrating an x-derivative over the triangle. -/
theorem tri_ftc_x (f f' : ℝ × ℝ → ℂ) (hf' : Continuous f')
    (hd : ∀ x y : ℝ, HasDerivAt (fun x => f (x, y)) (f' (x, y)) x) :
    (∫ p in Tri, f' p) = ∫ y in Set.Icc (0:ℝ) 1, (f (1 - y, y) - f (0, y)) := by
  refine (tri_fubini_x f' hf').trans ?_
  refine setIntegral_congr_fun measurableSet_Icc (fun y hy => ?_)
  have h1y : (0:ℝ) ≤ 1 - y := by linarith [hy.2]
  have hc : Continuous (fun x : ℝ => f' (x, y)) :=
    hf'.comp (continuous_id.prodMk continuous_const)
  have hI : (∫ x in (0:ℝ)..(1 - y), f' (x, y)) = f (1 - y, y) - f (0, y) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => f (x, y))
      (f' := fun x => f' (x, y)) (fun x _ => hd x y) (hc.intervalIntegrable _ _)
  have hE : (∫ x in Set.Icc (0:ℝ) (1 - y), f' (x, y)) = ∫ x in (0:ℝ)..(1 - y), f' (x, y) := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h1y]
  exact hE.trans hI

/-- Integrating a y-derivative over the triangle. -/
theorem tri_ftc_y (f f' : ℝ × ℝ → ℂ) (hf' : Continuous f')
    (hd : ∀ x y : ℝ, HasDerivAt (fun y => f (x, y)) (f' (x, y)) y) :
    (∫ p in Tri, f' p) = ∫ x in Set.Icc (0:ℝ) 1, (f (x, 1 - x) - f (x, 0)) := by
  refine (tri_fubini_y f' hf').trans ?_
  refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
  have h1x : (0:ℝ) ≤ 1 - x := by linarith [hx.2]
  have hc : Continuous (fun y : ℝ => f' (x, y)) :=
    hf'.comp (continuous_const.prodMk continuous_id)
  have hI : (∫ y in (0:ℝ)..(1 - x), f' (x, y)) = f (x, 1 - x) - f (x, 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => f (x, y))
      (f' := fun y => f' (x, y)) (fun y _ => hd x y) (hc.intervalIntegrable _ _)
  have hE : (∫ y in Set.Icc (0:ℝ) (1 - x), f' (x, y)) = ∫ y in (0:ℝ)..(1 - x), f' (x, y) := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h1x]
  exact hE.trans hI

theorem icc_eq (f : ℝ → ℂ) : (∫ u in Set.Icc (0:ℝ) 1, f u) = ∫ u in (0:ℝ)..1, f u := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

theorem interval_eq_Ioo (f : ℝ → ℂ) : (∫ u in (0:ℝ)..1, f u) = ∫ u in Set.Ioo (0:ℝ) 1, f u := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-! ### B. The parameter triangle `stdSimplex 2 ⊆ Fin 2 → ℝ` and Green's identity -/

/-- The affine 2-simplex integrates like the triangle in ℝ × ℝ. -/
theorem integral_param2 (F : Param 2 → ℂ) :
    (∫ t in stdSimplex 2, F t) = ∫ p in Tri, F ![p.1, p.2] := by
  have hsymm : ∀ p : ℝ × ℝ,
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm p = ![p.1, p.2] := by
    intro p
    rw [MeasurableEquiv.symm_apply_eq]
    exact Prod.ext rfl rfl
  have hpre : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm ⁻¹' stdSimplex 2 = Tri := by
    ext p
    simp only [Set.mem_preimage, hsymm]
    constructor
    · rintro ⟨h0, h1⟩
      have h2 : p.1 + p.2 ≤ 1 :=
        (Fin.sum_univ_two (![p.1, p.2] : Fin 2 → ℝ)).symm.trans_le h1
      exact ⟨h0 0, h0 1, h2⟩
    · rintro ⟨h0, h1, h2⟩
      exact ⟨Fin.forall_fin_two.mpr ⟨h0, h1⟩,
        (Fin.sum_univ_two (![p.1, p.2] : Fin 2 → ℝ)).trans_le h2⟩
  have hmp := ((volume_preserving_finTwoArrow ℝ).symm _).setIntegral_preimage_emb
    (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm.measurableEmbedding F (stdSimplex 2)
  refine hmp.symm.trans ?_
  rw [hpre]
  simp only [hsymm]

theorem vec2_continuous : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) :=
  continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_fst, continuous_snd⟩)

theorem vec2_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun u : ℝ => (![f u, g u] : Fin 2 → ℝ)) :=
  continuous_pi (Fin.forall_fin_two.mpr ⟨hf, hg⟩)

theorem ps00 : (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0 = 1 := by
  rw [Pi.single_eq_same]
theorem ps01 : (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1 = 0 :=
  Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide) (1:ℝ)
theorem ps10 : (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0 = 0 :=
  Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide) (1:ℝ)
theorem ps11 : (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1 = 1 := by
  rw [Pi.single_eq_same]

theorem hasDerivAt_vec2_fst (x y : ℝ) :
    HasDerivAt (fun x : ℝ => (![x, y] : Fin 2 → ℝ)) (Pi.single (0 : Fin 2) (1:ℝ)) x := by
  refine hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · exact (hasDerivAt_id' x).congr_deriv ps00.symm
  · exact (hasDerivAt_const _ _ : HasDerivAt (fun _ : ℝ => y) 0 x).congr_deriv ps01.symm

theorem hasDerivAt_vec2_snd (x y : ℝ) :
    HasDerivAt (fun y : ℝ => (![x, y] : Fin 2 → ℝ)) (Pi.single (1 : Fin 2) (1:ℝ)) y := by
  refine hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · exact (hasDerivAt_const _ _ : HasDerivAt (fun _ : ℝ => x) 0 y).congr_deriv ps10.symm
  · exact (hasDerivAt_id' y).congr_deriv ps11.symm

theorem half_x (g : Param 2 → ℂ) (hg : ContDiff ℝ 1 g) :
    (∫ p in Tri, fderiv ℝ g ![p.1, p.2] (Pi.single (0 : Fin 2) (1:ℝ))) =
      ∫ y in Set.Icc (0:ℝ) 1, (g ![1 - y, y] - g ![0, y]) := by
  have hcont : Continuous (fun p : ℝ × ℝ => fderiv ℝ g ![p.1, p.2] (Pi.single (0 : Fin 2) (1:ℝ))) :=
    ((hg.continuous_fderiv one_ne_zero).comp vec2_continuous).clm_apply continuous_const
  have hd : ∀ x y : ℝ, HasDerivAt (fun x : ℝ => g ![x, y])
      (fderiv ℝ g ![x, y] (Pi.single (0 : Fin 2) (1:ℝ))) x := by
    intro x y
    have hgd : HasFDerivAt g (fderiv ℝ g ![x, y]) ![x, y] :=
      (hg.differentiable one_ne_zero _).hasFDerivAt
    exact hgd.comp_hasDerivAt x (hasDerivAt_vec2_fst x y)
  exact tri_ftc_x (fun p => g ![p.1, p.2])
    (fun p => fderiv ℝ g ![p.1, p.2] (Pi.single (0 : Fin 2) (1:ℝ))) hcont hd

theorem half_y (g : Param 2 → ℂ) (hg : ContDiff ℝ 1 g) :
    (∫ p in Tri, fderiv ℝ g ![p.1, p.2] (Pi.single (1 : Fin 2) (1:ℝ))) =
      ∫ x in Set.Icc (0:ℝ) 1, (g ![x, 1 - x] - g ![x, 0]) := by
  have hcont : Continuous (fun p : ℝ × ℝ => fderiv ℝ g ![p.1, p.2] (Pi.single (1 : Fin 2) (1:ℝ))) :=
    ((hg.continuous_fderiv one_ne_zero).comp vec2_continuous).clm_apply continuous_const
  have hd : ∀ x y : ℝ, HasDerivAt (fun y : ℝ => g ![x, y])
      (fderiv ℝ g ![x, y] (Pi.single (1 : Fin 2) (1:ℝ))) y := by
    intro x y
    have hgd : HasFDerivAt g (fderiv ℝ g ![x, y]) ![x, y] :=
      (hg.differentiable one_ne_zero _).hasFDerivAt
    exact hgd.comp_hasDerivAt y (hasDerivAt_vec2_snd x y)
  exact tri_ftc_y (fun p => g ![p.1, p.2])
    (fun p => fderiv ℝ g ![p.1, p.2] (Pi.single (1 : Fin 2) (1:ℝ))) hcont hd

/-- Green's identity on the parameter triangle (u0, u1 ≥ 0, u0 + u1 ≤ 1), for C^1 functions g0, g1:
∫ (∂g1/∂u0 - ∂g0/∂u1) = ∫ g1(1-u,u) - ∫ g1(0,u) - ∫ g0(1-u,u) + ∫ g0(u,0). -/
theorem green_tri (g0 g1 : Param 2 → ℂ) (h0 : ContDiff ℝ 1 g0) (h1 : ContDiff ℝ 1 g1) :
    (∫ t in stdSimplex 2, (fderiv ℝ g1 t (Pi.single (0 : Fin 2) (1:ℝ)) -
        fderiv ℝ g0 t (Pi.single (1 : Fin 2) (1:ℝ)))) =
      (∫ u in (0:ℝ)..1, g1 ![1 - u, u]) - (∫ u in (0:ℝ)..1, g1 ![0, u])
        - (∫ u in (0:ℝ)..1, g0 ![1 - u, u]) + (∫ u in (0:ℝ)..1, g0 ![u, 0]) := by
  have hA : Continuous (fun p : ℝ × ℝ => fderiv ℝ g1 ![p.1, p.2] (Pi.single (0 : Fin 2) (1:ℝ))) :=
    ((h1.continuous_fderiv one_ne_zero).comp vec2_continuous).clm_apply continuous_const
  have hB : Continuous (fun p : ℝ × ℝ => fderiv ℝ g0 ![p.1, p.2] (Pi.single (1 : Fin 2) (1:ℝ))) :=
    ((h0.continuous_fderiv one_ne_zero).comp vec2_continuous).clm_apply continuous_const
  have key : (∫ t in stdSimplex 2, (fderiv ℝ g1 t (Pi.single (0 : Fin 2) (1:ℝ)) -
        fderiv ℝ g0 t (Pi.single (1 : Fin 2) (1:ℝ)))) =
      (∫ y in Set.Icc (0:ℝ) 1, (g1 ![1 - y, y] - g1 ![0, y])) -
        ∫ x in Set.Icc (0:ℝ) 1, (g0 ![x, 1 - x] - g0 ![x, 0]) := by
    calc (∫ t in stdSimplex 2, (fderiv ℝ g1 t (Pi.single (0 : Fin 2) (1:ℝ)) -
            fderiv ℝ g0 t (Pi.single (1 : Fin 2) (1:ℝ))))
        = ∫ p in Tri, (fderiv ℝ g1 ![p.1, p.2] (Pi.single (0 : Fin 2) (1:ℝ)) -
            fderiv ℝ g0 ![p.1, p.2] (Pi.single (1 : Fin 2) (1:ℝ))) := integral_param2 _
      _ = (∫ p in Tri, fderiv ℝ g1 ![p.1, p.2] (Pi.single (0 : Fin 2) (1:ℝ))) -
            ∫ p in Tri, fderiv ℝ g0 ![p.1, p.2] (Pi.single (1 : Fin 2) (1:ℝ)) :=
          integral_sub (tri_integrableOn _ hA) (tri_integrableOn _ hB)
      _ = (∫ y in Set.Icc (0:ℝ) 1, (g1 ![1 - y, y] - g1 ![0, y])) -
            ∫ x in Set.Icc (0:ℝ) 1, (g0 ![x, 1 - x] - g0 ![x, 0]) :=
          congrArg₂ (fun a b : ℂ => a - b) (half_x g1 h1) (half_y g0 h0)
  have va : Continuous (fun u : ℝ => (![1 - u, u] : Fin 2 → ℝ)) :=
    vec2_cont (continuous_const.sub continuous_id : Continuous fun u : ℝ => (1:ℝ) - u) continuous_id
  have vc : Continuous (fun u : ℝ => (![0, u] : Fin 2 → ℝ)) :=
    vec2_cont (continuous_const : Continuous fun _ : ℝ => (0:ℝ)) continuous_id
  have vb : Continuous (fun u : ℝ => (![u, 1 - u] : Fin 2 → ℝ)) :=
    vec2_cont continuous_id (continuous_const.sub continuous_id : Continuous fun u : ℝ => (1:ℝ) - u)
  have vd : Continuous (fun u : ℝ => (![u, 0] : Fin 2 → ℝ)) :=
    vec2_cont continuous_id (continuous_const : Continuous fun _ : ℝ => (0:ℝ))
  have ca : Continuous (fun u : ℝ => g1 ![1 - u, u]) := h1.continuous.comp va
  have cc : Continuous (fun u : ℝ => g1 ![0, u]) := h1.continuous.comp vc
  have cb : Continuous (fun u : ℝ => g0 ![u, 1 - u]) := h0.continuous.comp vb
  have cd : Continuous (fun u : ℝ => g0 ![u, 0]) := h0.continuous.comp vd
  have e1 : (∫ y in Set.Icc (0:ℝ) 1, (g1 ![1 - y, y] - g1 ![0, y])) =
      (∫ u in (0:ℝ)..1, g1 ![1 - u, u]) - ∫ u in (0:ℝ)..1, g1 ![0, u] :=
    (icc_eq _).trans
      (intervalIntegral.integral_sub (ca.intervalIntegrable 0 1) (cc.intervalIntegrable 0 1))
  have e2 : (∫ x in Set.Icc (0:ℝ) 1, (g0 ![x, 1 - x] - g0 ![x, 0])) =
      (∫ u in (0:ℝ)..1, g0 ![u, 1 - u]) - ∫ u in (0:ℝ)..1, g0 ![u, 0] :=
    (icc_eq _).trans
      (intervalIntegral.integral_sub (cb.intervalIntegrable 0 1) (cd.intervalIntegrable 0 1))
  have hsub : (∫ u in (0:ℝ)..1, g0 ![u, 1 - u]) = ∫ u in (0:ℝ)..1, g0 ![1 - u, u] := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
      (fun x : ℝ => g0 ![x, 1 - x]) (1:ℝ)
    simp only [sub_sub_cancel, sub_self, sub_zero] at h
    exact h.symm
  linear_combination key + e1 - e2 - hsub

/-! ### C. One-forms: the pulled-back form on the parameter plane -/

/-- A 1-form value as a continuous linear functional. -/
def oneFormCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E [⋀^Fin 1]→L[ℝ] ℂ) ≃ₗᵢ[ℝ] (E →L[ℝ] ℂ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)).symm

theorem oneForm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E [⋀^Fin 1]→L[ℝ] ℂ) (v : Fin 1 → E) : L v = oneFormCLM E L (v 0) := by
  obtain ⟨f, rfl⟩ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)).surjective L
  have h : oneFormCLM E
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1) f) = f :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
      (0 : Fin 1)).symm_apply_apply f
  have h1 : (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1) f) v
      = f (v 0) := by first | rfl | simp [ContinuousAlternatingMap.ofSubsingletonLIE]
  exact h1.trans (congrArg (fun g : E →L[ℝ] ℂ => g (v 0)) h.symm)

/-- The coefficient functions of the pulled-back 1-form G^*ω on the parameter plane. -/
def gfun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : E → E [⋀^Fin 1]→L[ℝ] ℂ) (G : Param 2 → E) (i : Fin 2) : Param 2 → ℂ :=
  fun t => oneFormCLM E (ω (G t)) (fderiv ℝ G t (Pi.single i (1:ℝ)))

theorem gfun_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : E → E [⋀^Fin 1]→L[ℝ] ℂ) (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (G : Param 2 → E) (hG : ∀ r : ℕ, ContDiff ℝ r G) (i : Fin 2) :
    ContDiff ℝ 1 (gfun ω G i) := by
  have hω1 : ContDiff ℝ 1 ω := by first | exact_mod_cast hω 1 | simpa using hω 1
  have hG1 : ContDiff ℝ 1 G := by first | exact_mod_cast hG 1 | simpa using hG 1
  have hG2 : ContDiff ℝ 2 G := by first | exact_mod_cast hG 2 | simpa using hG 2
  have hA : ContDiff ℝ 1 (fun t : Param 2 => oneFormCLM E (ω (G t))) :=
    ((oneFormCLM E).contDiff.comp hω1).comp hG1
  have hF : ContDiff ℝ 1 (fderiv ℝ G) := hG2.fderiv_right (m := 1) (le_of_eq one_add_one_eq_two)
  have hB : ContDiff ℝ 1 (fun t : Param 2 => fderiv ℝ G t (Pi.single i (1:ℝ))) :=
    hF.clm_apply contDiff_const
  exact hA.clm_apply hB

theorem hsa0 : ∀ j : Fin 1, (0 : Fin (1 + 1)).succAbove j = 1 := by decide
theorem hsa1 : ∀ j : Fin 1, (1 : Fin (1 + 1)).succAbove j = 0 := by decide

/-- The exterior derivative of a 1-form, on two tangent vectors. -/
theorem extDeriv_deg1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V → V [⋀^Fin 1]→L[ℝ] ℂ) (x : V) (hx : DifferentiableAt ℝ α x) (v : Fin (1 + 1) → V) :
    extDeriv α x v = fderiv ℝ (fun y => α y (fun _ : Fin 1 => v 1)) x (v 0) -
      fderiv ℝ (fun y => α y (fun _ : Fin 1 => v 0)) x (v 1) := by
  have h2 : ∀ f : Fin (1 + 1) → ℂ, ∑ i : Fin (1 + 1), f i = f 0 + f 1 :=
    fun f => Fin.sum_univ_two f
  have r0 : (0 : Fin (1 + 1)).removeNth v = fun _ : Fin 1 => v 1 :=
    funext fun j => congrArg v (hsa0 j)
  have r1 : (1 : Fin (1 + 1)).removeNth v = fun _ : Fin 1 => v 0 :=
    funext fun j => congrArg v (hsa1 j)
  have v0 : (0 : Fin (1 + 1)).val = 0 := rfl
  have v1 : (1 : Fin (1 + 1)).val = 1 := rfl
  rw [extDeriv_apply hx, h2]
  simp only [r0, r1, v0, v1, pow_zero, pow_one, one_smul, neg_smul]
  exact (sub_eq_add_neg _ _).symm

/-- The integrand of `simplexPeriod (dω)` on a smooth 2-simplex is the "curl" of the pulled-back form. -/
theorem extDeriv_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : E → E [⋀^Fin 1]→L[ℝ] ℂ) (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (G : Param 2 → E) (hG : ∀ r : ℕ, ContDiff ℝ r G) (t : Param 2) :
    extDeriv ω (G t) (fun i : Fin 2 => fderiv ℝ G t (Pi.single i (1:ℝ))) =
      fderiv ℝ (gfun ω G 1) t (Pi.single (0 : Fin 2) (1:ℝ)) -
        fderiv ℝ (gfun ω G 0) t (Pi.single (1 : Fin 2) (1:ℝ)) := by
  have hω1 : ContDiff ℝ 1 ω := by first | exact_mod_cast hω 1 | simpa using hω 1
  have hG1 : ContDiff ℝ 1 G := by first | exact_mod_cast hG 1 | simpa using hG 1
  have hG2 : ContDiff ℝ 2 G := by first | exact_mod_cast hG 2 | simpa using hG 2
  have hωd : DifferentiableAt ℝ ω (G t) := hω1.differentiable one_ne_zero (G t)
  have hGd : DifferentiableAt ℝ G t := hG1.differentiable one_ne_zero t
  have hF : ContDiff ℝ 1 (fderiv ℝ G) := hG2.fderiv_right (m := 1) (le_of_eq one_add_one_eq_two)
  have hfd : DifferentiableAt ℝ (fderiv ℝ G) t := hF.differentiable one_ne_zero t
  have hαd : DifferentiableAt ℝ
      (fun y : Param 2 => (ω (G y)).compContinuousLinearMap (fderiv ℝ G y)) t :=
    DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap (hωd.comp t hGd) hfd
  have hpb : extDeriv (fun y : Param 2 => (ω (G y)).compContinuousLinearMap (fderiv ℝ G y)) t =
      (extDeriv ω (G t)).compContinuousLinearMap (fderiv ℝ G t) :=
    extDeriv_pullback hωd hG2.contDiffAt (le_of_eq minSmoothness_of_isRCLikeNormedField)
  have hg : ∀ i : Fin 2, (fun y : Param 2 => (ω (G y)).compContinuousLinearMap (fderiv ℝ G y)
      (fun _ : Fin 1 => (Pi.single i (1:ℝ) : Param 2))) = gfun ω G i :=
    fun i => funext fun y =>
      oneForm_apply (ω (G y)) (fun _ : Fin 1 => fderiv ℝ G y (Pi.single i (1:ℝ)))
  calc extDeriv ω (G t) (fun i : Fin 2 => fderiv ℝ G t (Pi.single i (1:ℝ)))
      = extDeriv (fun y : Param 2 => (ω (G y)).compContinuousLinearMap (fderiv ℝ G y)) t
          (fun i : Fin 2 => (Pi.single i (1:ℝ) : Param 2)) :=
        (congrArg (fun L : Param 2 [⋀^Fin (1 + 1)]→L[ℝ] ℂ =>
          L (fun i : Fin 2 => (Pi.single i (1:ℝ) : Param 2))) hpb).symm
    _ = fderiv ℝ (fun y : Param 2 => (ω (G y)).compContinuousLinearMap (fderiv ℝ G y)
            (fun _ : Fin 1 => (Pi.single (1 : Fin 2) (1:ℝ) : Param 2))) t
              (Pi.single (0 : Fin 2) (1:ℝ))
        - fderiv ℝ (fun y : Param 2 => (ω (G y)).compContinuousLinearMap (fderiv ℝ G y)
            (fun _ : Fin 1 => (Pi.single (0 : Fin 2) (1:ℝ) : Param 2))) t
              (Pi.single (1 : Fin 2) (1:ℝ)) :=
        extDeriv_deg1 _ t hαd _
    _ = fderiv ℝ (gfun ω G 1) t (Pi.single (0 : Fin 2) (1:ℝ)) -
          fderiv ℝ (gfun ω G 0) t (Pi.single (1 : Fin 2) (1:ℝ)) :=
        congrArg₂ (fun a b : Param 2 → ℂ => fderiv ℝ a t (Pi.single (0 : Fin 2) (1:ℝ)) -
          fderiv ℝ b t (Pi.single (1 : Fin 2) (1:ℝ))) (hg 1) (hg 0)

/-! ### D. The three edges of a 2-simplex in affine coordinates -/

/-- `faceC i j m` is the coordinate u_j of the image of vertex m of the 1-simplex under face i. -/
def faceC (i : Fin 3) (j m : Fin 2) : ℝ := if i.succAbove m = j.succ then 1 else 0
def faceBase (i : Fin 3) : Param 2 := fun j => faceC i j 0
def faceDir (i : Fin 3) : Param 2 := fun j => faceC i j 1 - faceC i j 0
/-- Affine coordinates in the 2-simplex of the point with affine coordinate u on face i. -/
def facePt (i : Fin 3) (u : ℝ) : Param 2 := faceBase i + u • faceDir i

theorem fc000 : faceC 0 0 0 = 1 := by unfold faceC; exact if_pos (by decide)
theorem fc001 : faceC 0 0 1 = 0 := by unfold faceC; exact if_neg (by decide)
theorem fc010 : faceC 0 1 0 = 0 := by unfold faceC; exact if_neg (by decide)
theorem fc011 : faceC 0 1 1 = 1 := by unfold faceC; exact if_pos (by decide)
theorem fc100 : faceC 1 0 0 = 0 := by unfold faceC; exact if_neg (by decide)
theorem fc101 : faceC 1 0 1 = 0 := by unfold faceC; exact if_neg (by decide)
theorem fc110 : faceC 1 1 0 = 0 := by unfold faceC; exact if_neg (by decide)
theorem fc111 : faceC 1 1 1 = 1 := by unfold faceC; exact if_pos (by decide)
theorem fc200 : faceC 2 0 0 = 0 := by unfold faceC; exact if_neg (by decide)
theorem fc201 : faceC 2 0 1 = 1 := by unfold faceC; exact if_pos (by decide)
theorem fc210 : faceC 2 1 0 = 0 := by unfold faceC; exact if_neg (by decide)
theorem fc211 : faceC 2 1 1 = 0 := by unfold faceC; exact if_neg (by decide)

theorem facePt_zero (u : ℝ) : facePt 0 u = ![1 - u, u] := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · show faceC 0 0 0 + u * (faceC 0 0 1 - faceC 0 0 0) = 1 - u
    rw [fc000, fc001]
    ring
  · show faceC 0 1 0 + u * (faceC 0 1 1 - faceC 0 1 0) = u
    rw [fc010, fc011]
    ring

theorem facePt_one (u : ℝ) : facePt 1 u = ![0, u] := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · show faceC 1 0 0 + u * (faceC 1 0 1 - faceC 1 0 0) = 0
    rw [fc100, fc101]
    ring
  · show faceC 1 1 0 + u * (faceC 1 1 1 - faceC 1 1 0) = u
    rw [fc110, fc111]
    ring

theorem facePt_two (u : ℝ) : facePt 2 u = ![u, 0] := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · show faceC 2 0 0 + u * (faceC 2 0 1 - faceC 2 0 0) = u
    rw [fc200, fc201]
    ring
  · show faceC 2 1 0 + u * (faceC 2 1 1 - faceC 2 1 0) = 0
    rw [fc210, fc211]
    ring

theorem faceDir_zero :
    faceDir 0 = (Pi.single (1 : Fin 2) (1:ℝ) : Param 2) - (Pi.single (0 : Fin 2) (1:ℝ) : Param 2) := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · show faceC 0 0 1 - faceC 0 0 0 =
      (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0 - (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0
    rw [fc001, fc000, ps10, ps00]
  · show faceC 0 1 1 - faceC 0 1 0 =
      (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1 - (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1
    rw [fc011, fc010, ps11, ps01]

theorem faceDir_one : faceDir 1 = (Pi.single (1 : Fin 2) (1:ℝ) : Param 2) := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · show faceC 1 0 1 - faceC 1 0 0 = (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0
    rw [fc101, fc100, ps10, sub_zero]
  · show faceC 1 1 1 - faceC 1 1 0 = (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1
    rw [fc111, fc110, ps11, sub_zero]

theorem faceDir_two : faceDir 2 = (Pi.single (0 : Fin 2) (1:ℝ) : Param 2) := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · show faceC 2 0 1 - faceC 2 0 0 = (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0
    rw [fc201, fc200, ps00, sub_zero]
  · show faceC 2 1 1 - faceC 2 1 0 = (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1
    rw [fc211, fc210, ps01, sub_zero]

theorem facePt_hasDerivAt (i : Fin 3) (u : ℝ) : HasDerivAt (facePt i) (faceDir i) u :=
  (((hasDerivAt_id' u).smul_const (faceDir i)).const_add (faceBase i)).congr_deriv
    (one_smul ℝ (faceDir i))

theorem facePt_contDiff (i : Fin 3) (r : ℕ) :
    ContDiff ℝ r (fun x : Param 1 => facePt i (x 0)) := by
  show ContDiff ℝ r (fun x : Param 1 => faceBase i + x 0 • faceDir i)
  exact contDiff_const.add ((contDiff_apply ℝ ℝ (0 : Fin 1)).smul contDiff_const)

/-- Face i of a 2-simplex, in affine coordinates: a barycentric point t of the 1-simplex goes to
`facePt i (t 1)`. -/
theorem face_param (i : Fin 3) (t : BarySimplex 1) :
    (fun j : Fin 2 => (_root_.stdSimplex.map i.succAbove t).val j.succ) = facePt i (t.val 1) := by
  funext j
  have hsum : t.val 0 + t.val 1 = 1 := (Fin.sum_univ_two t.val).symm.trans t.property.2
  have hmap : (_root_.stdSimplex.map i.succAbove t).val j.succ =
      (if i.succAbove 0 = j.succ then t.val 0 else 0) +
        (if i.succAbove 1 = j.succ then t.val 1 else 0) :=
    (FunOnFinite.linearMap_apply_apply ℝ ℝ i.succAbove t.val j.succ).trans
      ((Finset.sum_filter _ _).trans (Fin.sum_univ_two _))
  show (_root_.stdSimplex.map i.succAbove t).val j.succ =
    faceC i j 0 + t.val 1 * (faceC i j 1 - faceC i j 0)
  rw [hmap]
  unfold faceC
  split_ifs <;> linarith

/-- The barycentric point (1 - u, u) of the 1-simplex. -/
def baryFn (u : ℝ) : Fin (1 + 1) → ℝ := fun m => if m = 0 then 1 - u else u

theorem baryFn_mem (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    baryFn u ∈ _root_.stdSimplex ℝ (Fin (1 + 1)) := by
  have h10 : ¬ ((1 : Fin (1 + 1)) = 0) := by decide
  refine ⟨fun m => ?_, ?_⟩
  · show 0 ≤ (if m = 0 then 1 - u else u)
    split_ifs
    · linarith [hu.2]
    · exact hu.1
  · refine (Fin.sum_univ_two (baryFn u)).trans ?_
    show (if (0 : Fin (1 + 1)) = 0 then 1 - u else u) +
      (if (1 : Fin (1 + 1)) = 0 then 1 - u else u) = 1
    rw [if_pos rfl, if_neg h10]
    ring

def baryPt (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : BarySimplex 1 := ⟨baryFn u, baryFn_mem u hu⟩

theorem baryPt_succ (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (fun j : Fin 1 => (baryPt u hu).val j.succ) = fun _ => u := by
  funext j
  show (if j.succ = 0 then 1 - u else u) = u
  exact if_neg (Fin.succ_ne_zero j)

theorem baryPt_one (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : (baryPt u hu).val 1 = u := by
  have h10 : ¬ ((1 : Fin (1 + 1)) = 0) := by decide
  show (if (1 : Fin (1 + 1)) = 0 then 1 - u else u) = u
  exact if_neg h10

/-! ### E. The period of a 1-form on a smooth curve depends only on the curve on [0, 1] -/

theorem curve_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : E → E [⋀^Fin 1]→L[ℝ] ℂ) (H : Param 1 → E) (K K' : ℝ → E)
    (hH : ∀ r : ℕ, ContDiff ℝ r H) (hK : ∀ u : ℝ, HasDerivAt K (K' u) u)
    (hagree : ∀ u ∈ Set.Icc (0:ℝ) 1, H (fun _ : Fin 1 => u) = K u) :
    (∫ t in stdSimplex 1, ω (H t) (fun j : Fin 1 => fderiv ℝ H t (Pi.single j (1:ℝ)))) =
      ∫ u in (0:ℝ)..1, ω (K u) (fun _ : Fin 1 => K' u) := by
  have hpt : ∀ u ∈ Set.Ioo (0:ℝ) 1,
      ω (H (fun _ : Fin 1 => u))
          (fun j : Fin 1 => fderiv ℝ H (fun _ : Fin 1 => u) (Pi.single j (1:ℝ))) =
        ω (K u) (fun _ : Fin 1 => K' u) := by
    intro u hu
    have hIcc : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
    have hc : HasDerivAt (fun v : ℝ => (fun _ : Fin 1 => v)) (fun _ : Fin 1 => (1:ℝ)) u :=
      hasDerivAt_pi.mpr (fun _ => hasDerivAt_id' u)
    have hHf : HasFDerivAt H (fderiv ℝ H (fun _ : Fin 1 => u)) (fun _ : Fin 1 => u) :=
      ((hH 1).differentiable (by norm_num) _).hasFDerivAt
    have hK1 : HasDerivAt (fun v : ℝ => H (fun _ : Fin 1 => v))
        (fderiv ℝ H (fun _ : Fin 1 => u) (fun _ : Fin 1 => (1:ℝ))) u :=
      hHf.comp_hasDerivAt u hc
    have hev : Filter.EventuallyEq (nhds u) (fun v : ℝ => H (fun _ : Fin 1 => v)) K :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds hu.1 hu.2) (fun v hv => hagree v hv)
    have hd : fderiv ℝ H (fun _ : Fin 1 => u) (fun _ : Fin 1 => (1:ℝ)) = K' u :=
      hK1.unique ((hK u).congr_of_eventuallyEq hev)
    have hps : ∀ j : Fin 1, (Pi.single j (1:ℝ) : Fin 1 → ℝ) = fun _ => 1 := by
      intro j
      funext k
      rw [Subsingleton.elim k j, Pi.single_eq_same]
    have e1 : (fun j : Fin 1 => fderiv ℝ H (fun _ : Fin 1 => u) (Pi.single j (1:ℝ))) =
        fun _ : Fin 1 => K' u :=
      funext fun j => by rw [hps j]; exact hd
    rw [e1, hagree u hIcc]
  calc (∫ t in stdSimplex 1, ω (H t) (fun j : Fin 1 => fderiv ℝ H t (Pi.single j (1:ℝ))))
      = ∫ u in (0:ℝ)..1, ω (H (fun _ : Fin 1 => u))
          (fun j : Fin 1 => fderiv ℝ H (fun _ : Fin 1 => u) (Pi.single j (1:ℝ))) :=
        integral_param1 _
    _ = ∫ u in Set.Ioo (0:ℝ) 1, ω (H (fun _ : Fin 1 => u))
          (fun j : Fin 1 => fderiv ℝ H (fun _ : Fin 1 => u) (Pi.single j (1:ℝ))) :=
        interval_eq_Ioo _
    _ = ∫ u in Set.Ioo (0:ℝ) 1, ω (K u) (fun _ : Fin 1 => K' u) :=
        setIntegral_congr_fun measurableSet_Ioo hpt
    _ = ∫ u in (0:ℝ)..1, ω (K u) (fun _ : Fin 1 => K' u) := (interval_eq_Ioo _).symm

/-- The period of a 1-form on face i of a smooth 2-simplex, as an edge integral in the affine
coordinates of the 2-simplex. -/
theorem face_period {n : ℕ} (ω : AmbientForm (HSpace n) 1) (s : Simplex (1 + 1) (HSpace n))
    (hs : IsSmoothSimplex s) (i : Fin (1 + 2)) :
    simplexPeriod ω (simplexFace s i) =
      ∫ u in (0:ℝ)..1, ω (simplexExtension s (facePt i u))
        (fun _ : Fin 1 => fderiv ℝ (simplexExtension s) (facePt i u) (faceDir i)) := by
  obtain ⟨hGr, hGs⟩ := simplexExtension_spec hs
  have hface : ∀ t : BarySimplex 1,
      simplexFace s i t = simplexExtension s (facePt i (t.val 1)) := by
    intro t
    calc simplexFace s i t = s (_root_.stdSimplex.map i.succAbove t) := rfl
      _ = simplexExtension s (fun j => (_root_.stdSimplex.map i.succAbove t).val j.succ) :=
          (hGs _).symm
      _ = simplexExtension s (facePt i (t.val 1)) :=
          congrArg (simplexExtension s) (face_param i t)
  have hsF : IsSmoothSimplex (simplexFace s i) :=
    ⟨fun x : Param 1 => simplexExtension s (facePt i (x 0)),
      fun r => (hGr r).comp (facePt_contDiff i r), fun t => (hface t).symm⟩
  obtain ⟨hHr, hHs⟩ := simplexExtension_spec hsF
  have hagree : ∀ u ∈ Set.Icc (0:ℝ) 1,
      simplexExtension (simplexFace s i) (fun _ : Fin 1 => u) =
        simplexExtension s (facePt i u) := by
    intro u hu
    calc simplexExtension (simplexFace s i) (fun _ : Fin 1 => u)
        = simplexExtension (simplexFace s i) (fun j : Fin 1 => (baryPt u hu).val j.succ) :=
          congrArg (simplexExtension (simplexFace s i)) (baryPt_succ u hu).symm
      _ = simplexFace s i (baryPt u hu) := hHs _
      _ = simplexExtension s (facePt i ((baryPt u hu).val 1)) := hface _
      _ = simplexExtension s (facePt i u) :=
          congrArg (fun v : ℝ => simplexExtension s (facePt i v)) (baryPt_one u hu)
  have hK : ∀ u : ℝ, HasDerivAt (fun v : ℝ => simplexExtension s (facePt i v))
      (fderiv ℝ (simplexExtension s) (facePt i u) (faceDir i)) u := by
    intro u
    have hGf : HasFDerivAt (simplexExtension s) (fderiv ℝ (simplexExtension s) (facePt i u))
        (facePt i u) := ((hGr 1).differentiable (by norm_num) _).hasFDerivAt
    exact hGf.comp_hasDerivAt u (facePt_hasDerivAt i u)
  exact curve_congr ω (simplexExtension (simplexFace s i))
    (fun v : ℝ => simplexExtension s (facePt i v))
    (fun u : ℝ => fderiv ℝ (simplexExtension s) (facePt i u) (faceDir i)) hHr hK hagree

/-! ### F. Stokes for one smooth 2-simplex, then for chains -/

/-- Stokes for one smooth 2-simplex: face 0 - face 1 + face 2 of ω equals the period of dω. -/
theorem stokes1_simplex {n : ℕ} (ω : AmbientForm (HSpace n) 1) (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (s : Simplex (1 + 1) (HSpace n)) (hs : IsSmoothSimplex s) :
    (∑ i : Fin (1 + 2), (((-1 : ℚ) ^ i.val : ℚ) : ℂ) * simplexPeriod ω (simplexFace s i)) =
      simplexPeriod (fun x => extDeriv ω x) s := by
  obtain ⟨hGr, -⟩ := simplexExtension_spec hs
  have hg0 : ContDiff ℝ 1 (gfun ω (simplexExtension s) 0) := gfun_contDiff ω hω _ hGr 0
  have hg1 : ContDiff ℝ 1 (gfun ω (simplexExtension s) 1) := gfun_contDiff ω hω _ hGr 1
  have hI : simplexPeriod (fun x => extDeriv ω x) s =
      ∫ t in stdSimplex 2, (fderiv ℝ (gfun ω (simplexExtension s) 1) t (Pi.single (0 : Fin 2) (1:ℝ)) -
        fderiv ℝ (gfun ω (simplexExtension s) 0) t (Pi.single (1 : Fin 2) (1:ℝ))) :=
    congrArg (fun F : Param 2 → ℂ => ∫ t in stdSimplex 2, F t)
      (funext fun t => extDeriv_pull ω hω (simplexExtension s) hGr t)
  have hT : simplexPeriod (fun x => extDeriv ω x) s =
      (∫ u in (0:ℝ)..1, gfun ω (simplexExtension s) 1 ![1 - u, u])
        - (∫ u in (0:ℝ)..1, gfun ω (simplexExtension s) 1 ![0, u])
        - (∫ u in (0:ℝ)..1, gfun ω (simplexExtension s) 0 ![1 - u, u])
        + (∫ u in (0:ℝ)..1, gfun ω (simplexExtension s) 0 ![u, 0]) :=
    hI.trans (green_tri (gfun ω (simplexExtension s) 0) (gfun ω (simplexExtension s) 1) hg0 hg1)
  have va : Continuous (fun u : ℝ => (![1 - u, u] : Fin 2 → ℝ)) :=
    vec2_cont (continuous_const.sub continuous_id : Continuous fun u : ℝ => (1:ℝ) - u) continuous_id
  have ca1 : Continuous (fun u : ℝ => gfun ω (simplexExtension s) 1 ![1 - u, u]) :=
    hg1.continuous.comp va
  have ca0 : Continuous (fun u : ℝ => gfun ω (simplexExtension s) 0 ![1 - u, u]) :=
    hg0.continuous.comp va
  have hΦ0 : ∀ u : ℝ, ω (simplexExtension s (facePt 0 u))
      (fun _ : Fin 1 => fderiv ℝ (simplexExtension s) (facePt 0 u) (faceDir 0)) =
      gfun ω (simplexExtension s) 1 ![1 - u, u] - gfun ω (simplexExtension s) 0 ![1 - u, u] := by
    intro u
    refine (oneForm_apply _ _).trans ?_
    show oneFormCLM (HSpace n) (ω (simplexExtension s (facePt 0 u)))
      (fderiv ℝ (simplexExtension s) (facePt 0 u) (faceDir 0)) = _
    rw [facePt_zero, faceDir_zero, map_sub, map_sub]
    rfl
  have hΦ1 : ∀ u : ℝ, ω (simplexExtension s (facePt 1 u))
      (fun _ : Fin 1 => fderiv ℝ (simplexExtension s) (facePt 1 u) (faceDir 1)) =
      gfun ω (simplexExtension s) 1 ![0, u] := by
    intro u
    refine (oneForm_apply _ _).trans ?_
    show oneFormCLM (HSpace n) (ω (simplexExtension s (facePt 1 u)))
      (fderiv ℝ (simplexExtension s) (facePt 1 u) (faceDir 1)) = _
    rw [facePt_one, faceDir_one]
    rfl
  have hΦ2 : ∀ u : ℝ, ω (simplexExtension s (facePt 2 u))
      (fun _ : Fin 1 => fderiv ℝ (simplexExtension s) (facePt 2 u) (faceDir 2)) =
      gfun ω (simplexExtension s) 0 ![u, 0] := by
    intro u
    refine (oneForm_apply _ _).trans ?_
    show oneFormCLM (HSpace n) (ω (simplexExtension s (facePt 2 u)))
      (fderiv ℝ (simplexExtension s) (facePt 2 u) (faceDir 2)) = _
    rw [facePt_two, faceDir_two]
    rfl
  have hF0 : simplexPeriod ω (simplexFace s 0) =
      (∫ u in (0:ℝ)..1, gfun ω (simplexExtension s) 1 ![1 - u, u]) -
        ∫ u in (0:ℝ)..1, gfun ω (simplexExtension s) 0 ![1 - u, u] :=
    ((face_period ω s hs 0).trans
      (congrArg (fun F : ℝ → ℂ => ∫ u in (0:ℝ)..1, F u) (funext hΦ0))).trans
      (intervalIntegral.integral_sub (ca1.intervalIntegrable 0 1) (ca0.intervalIntegrable 0 1))
  have hF1 : simplexPeriod ω (simplexFace s 1) =
      ∫ u in (0:ℝ)..1, gfun ω (simplexExtension s) 1 ![0, u] :=
    (face_period ω s hs 1).trans
      (congrArg (fun F : ℝ → ℂ => ∫ u in (0:ℝ)..1, F u) (funext hΦ1))
  have hF2 : simplexPeriod ω (simplexFace s 2) =
      ∫ u in (0:ℝ)..1, gfun ω (simplexExtension s) 0 ![u, 0] :=
    (face_period ω s hs 2).trans
      (congrArg (fun F : ℝ → ℂ => ∫ u in (0:ℝ)..1, F u) (funext hΦ2))
  have hsum : (∑ i : Fin (1 + 2), (((-1 : ℚ) ^ i.val : ℚ) : ℂ) * simplexPeriod ω (simplexFace s i)) =
      simplexPeriod ω (simplexFace s 0) - simplexPeriod ω (simplexFace s 1) +
        simplexPeriod ω (simplexFace s 2) := by
    refine (Fin.sum_univ_three _).trans ?_
    show (((-1 : ℚ) ^ (0:ℕ) : ℚ) : ℂ) * simplexPeriod ω (simplexFace s 0) +
        (((-1 : ℚ) ^ (1:ℕ) : ℚ) : ℂ) * simplexPeriod ω (simplexFace s 1) +
        (((-1 : ℚ) ^ (2:ℕ) : ℚ) : ℂ) * simplexPeriod ω (simplexFace s 2) = _
    push_cast
    ring
  refine hsum.trans ?_
  linear_combination hF0 - hF1 + hF2 - hT

/-- S1 for one simplex with a rational coefficient. -/
theorem period_boundary_deg1_single {n : ℕ} (ω : AmbientForm (HSpace n) 1)
    (hω : ∀ r : ℕ, ContDiff ℝ r ω) (s : Simplex (1 + 1) (HSpace n)) (hs : IsSmoothSimplex s)
    (q : ℚ) :
    period ω (boundary 1 (Finsupp.single s q)) =
      period (fun x => extDeriv ω x) (Finsupp.single s q) := by
  have key : period ω (∑ i : Fin (1 + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val)) =
      ∑ i : Fin (1 + 2), (((-1 : ℚ) ^ i.val : ℚ) : ℂ) * simplexPeriod ω (simplexFace s i) := by
    rw [period_finsum]
    exact Finset.sum_congr rfl (fun i _ => period_single ω _ _)
  calc period ω (boundary 1 (Finsupp.single s q))
      = (q : ℂ) * period ω
          (∑ i : Fin (1 + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val)) := by
        rw [boundary_single, period_smul]
    _ = (q : ℂ) * simplexPeriod (fun x => extDeriv ω x) s :=
        congrArg (fun z : ℂ => (q : ℂ) * z) (key.trans (stokes1_simplex ω hω s hs))
    _ = period (fun x => extDeriv ω x) (Finsupp.single s q) := (period_single _ s q).symm

/-- S1: Stokes in degree 1, sign +. For a smooth 1-form ω on the ambient space and a smooth
2-chain b, the period of ω on the boundary of b is the period of dω on b. -/
theorem period_boundary_deg1 {n : ℕ} (ω : AmbientForm (HSpace n) 1)
    (hω : ∀ r : ℕ, ContDiff ℝ r ω) (b : Chain (1 + 1) (HSpace n)) (hb : IsSmoothChain b) :
    period ω (boundary 1 b) = period (fun x => extDeriv ω x) b := by
  classical
  have hsum : b = ∑ s ∈ b.support, Finsupp.single s (b s) := (Finsupp.sum_single b).symm
  rw [hsum, map_sum, period_finsum, period_finsum]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  exact period_boundary_deg1_single ω hω s (hb s (Finsupp.mem_support_iff.mp hs)) (b s)

end Stokes1

/-! ## hodge-lean2, P5 (IDEAS.md B3 = PLAN L11): sanity check of the type convention in `OffDiagonalTest`.
On a holomorphic k-dimensional piece (d = k), every closed off-diagonal test form of degree 2k pulls back
to ZERO on tangent vectors. Reason: a real alternating 2k-form on C^k is a multiple of the real determinant,
so rotating all arguments by a unit z multiplies it by det(z) = |z|^(2k) = 1, while the type condition
multiplies it by z^a conj(z)^b, which is not 1 for some unit z when a ≠ b. -/

section TopDegree

/-- A real-valued top-degree alternating map transforms by the determinant. -/
theorem alt_comp_eq_det_mul {M : Type*} [AddCommGroup M] [Module ℝ M] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Module.Basis ι ℝ M) (ψ : M [⋀^ι]→ₗ[ℝ] ℝ) (f : M →ₗ[ℝ] M) (v : ι → M) :
    ψ (f ∘ v) = LinearMap.det f * ψ v := by
  have h := ψ.eq_smul_basis_det e
  rw [h]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Module.Basis.det_comp]
  ring

/-- The same for complex-valued real alternating maps (apply it to real and imaginary parts). -/
theorem altC_comp_eq_det_mul {M : Type*} [AddCommGroup M] [Module ℝ M] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Module.Basis ι ℝ M) (φ : M [⋀^ι]→ₗ[ℝ] ℂ) (f : M →ₗ[ℝ] M) (v : ι → M) :
    φ (f ∘ v) = ((LinearMap.det f : ℝ) : ℂ) * φ v := by
  have hre := alt_comp_eq_det_mul e (Complex.reLm.compAlternatingMap φ) f v
  have him := alt_comp_eq_det_mul e (Complex.imLm.compAlternatingMap φ) f v
  simp only [LinearMap.compAlternatingMap_apply, Complex.reLm_coe, Complex.imLm_coe] at hre him
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    exact hre
  · rw [Complex.im_ofReal_mul]
    exact him

/-- Real determinant of multiplication by z on C^k. -/
theorem det_rot (k : ℕ) (z : ℂ) :
    LinearMap.det ((z • LinearMap.id : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ)).restrictScalars ℝ) =
      Complex.normSq z ^ k := by
  rw [LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, mul_one,
    Module.finrank_fin_fun, map_pow, Algebra.norm_complex_apply]

theorem finrank_chart (k : ℕ) : Module.finrank ℝ (Fin k → ℂ) = 2 * k := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

/-- Rotating all arguments of a top-degree real alternating form on C^k by a unit z changes nothing. -/
theorem top_form_rotation {k : ℕ} (φ : (Fin k → ℂ) [⋀^Fin (2 * k)]→ₗ[ℝ] ℂ) {z : ℂ}
    (hz : ‖z‖ = 1) (v : Fin (2 * k) → Fin k → ℂ) : φ (fun i => z • v i) = φ v := by
  classical
  let e : Module.Basis (Fin (2 * k)) ℝ (Fin k → ℂ) :=
    Module.finBasisOfFinrankEq (R := ℝ) (M := Fin k → ℂ) (finrank_chart k)
  have h := altC_comp_eq_det_mul e φ
    ((z • LinearMap.id : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ)).restrictScalars ℝ) v
  have hcomp : (⇑((z • LinearMap.id : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ)).restrictScalars ℝ) ∘ v) =
      fun i => z • v i := rfl
  have hn : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz]
    norm_num
  rw [hcomp, det_rot, hn, one_pow, Complex.ofReal_one, one_mul] at h
  exact h

/-- For a ≠ b there is a unit z with z^a conj(z)^b ≠ 1 (take z = exp(i π / (a - b))). -/
theorem exists_unit_ne_one {a b : ℕ} (hne : a ≠ b) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ a * star z ^ b ≠ 1 := by
  have hd : ((a : ℝ) - b) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  set θ : ℝ := Real.pi / ((a : ℝ) - b) with hθ
  refine ⟨Complex.exp (θ * Complex.I), Complex.norm_exp_ofReal_mul_I θ, ?_⟩
  have hstar : star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  have hr : ((a : ℝ) - b) * θ = Real.pi := by
    rw [hθ]
    field_simp
  have hc : ((a : ℂ) - b) * (θ : ℂ) = (Real.pi : ℂ) := by exact_mod_cast hr
  have harg : (a : ℂ) * (θ * Complex.I) + (b : ℂ) * (-(θ * Complex.I)) = Real.pi * Complex.I := by
    linear_combination Complex.I * hc
  rw [hstar, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, harg,
    Complex.exp_pi_mul_I]
  norm_num

/-- A top-degree real alternating form on C^k of pure off-diagonal rotation type vanishes. -/
theorem offDiag_top_vanish {k a b : ℕ} (hne : a ≠ b) (φ : (Fin k → ℂ) [⋀^Fin (2 * k)]→ₗ[ℝ] ℂ)
    (htype : ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2 * k) → Fin k → ℂ,
      φ (fun j => z • v j) = (z ^ a * (star z) ^ b) * φ v) : φ = 0 := by
  ext v
  obtain ⟨z, hz, hne1⟩ := exists_unit_ne_one hne
  have h1 := htype z hz v
  rw [top_form_rotation φ hz v] at h1
  have h2 : (z ^ a * star z ^ b - 1) * φ v = 0 := by linear_combination -h1
  rw [AlternatingMap.zero_apply]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne1)

/-- P5 in the statement's own terms: on a k-dimensional holomorphic lift into X (d = k), every
off-diagonal test form of degree 2k vanishes on the pushed-forward tangent vectors. So the period
hypothesis of `main` is automatic for chains carried by such pieces, as it should be classically. -/
theorem offDiagonalTest_vanish_top {n k : ℕ} {X : Set (HSpace n)}
    {ω : AmbientForm (HSpace n) (2 * k)} (hω : OffDiagonalTest X k k ω)
    {U : Set (HChartSpace k)} {g : HChartSpace k → (Fin (n + 1) → ℂ)} (hg : HolLiftInto X U g)
    {u : HChartSpace k} (hu : u ∈ U) (v : Fin (2 * k) → HChartSpace k) :
    ω (projPt (g u)) (fun j => fderiv ℝ (fun t => projPt (g t)) u (v j)) = 0 := by
  obtain ⟨_, a, b, _, hne, hall⟩ := hω
  obtain ⟨_, hrot⟩ := hall U g hg u hu
  let φ : (Fin k → ℂ) [⋀^Fin (2 * k)]→ₗ[ℝ] ℂ :=
    ((ω (projPt (g u))).compContinuousLinearMap
      (fderiv ℝ (fun t => projPt (g t)) u)).toAlternatingMap
  have hφ : φ = 0 := offDiag_top_vanish hne φ (fun z hz w => hrot z hz w)
  have h2 : φ v = 0 := by rw [hφ, AlternatingMap.zero_apply]
  exact h2


end TopDegree

/-! ## Tangency (hodge-tangency)

A smooth simplex with image in X has, at every point p of the CLOSED parameter simplex, a derivative that
factors through the derivative of a chart of X at the corresponding point. Consequences: the integrand of
`simplexPeriod` only sees the form restricted to chart-tangent vectors; a form closed along X has
`period (dω) b = 0` on smooth chains in X (the right-hand side of Stokes, i.e. S2 modulo S1); and for d = k
every off-diagonal test form has zero period on smooth 2k-chains in X.

Route: no inverse function theorem and no smoothness of the chart beyond real differentiability at one point
(which follows from `HolLiftInto`). The chart inverse h gives a continuous c = h ∘ G with chart ∘ c = G near p
inside the simplex; `HasFDerivWithinAt.of_comp_of_leftInverse` (injective derivative has a continuous left
inverse in finite dimension) makes c differentiable within the simplex; the chain rule and uniqueness of
derivatives within a convex set with non-empty interior finish. -/

section Tangency

open Filter Topology

theorem simplexExtension_spec' {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Simplex k E} (hs : IsSmoothSimplex s) :
    (∀ r : ℕ, ContDiff ℝ r (simplexExtension s)) ∧
      ∀ t : BarySimplex k, simplexExtension s (fun i => t.val i.succ) = s t := by
  have hext : simplexExtension s = Classical.choose hs := by
    unfold simplexExtension
    exact dif_pos hs
  rw [hext]
  exact Classical.choose_spec hs

/-- Rung 1+2, abstract form. If `f ∘ c = G` near `p` within `S`, `c` is continuous at `p` within `S`,
`f` is differentiable at `c p` with INJECTIVE derivative `D`, and `S` has unique derivatives at `p`, then
`c` is differentiable within `S` at `p` and the derivative of `G` factors through `D`. -/
theorem fderiv_factor_of_local_lift {E F P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : E → F} {c : P → E} {G : P → F} {S : Set P} {p : P}
    {D : E →L[ℝ] F} {G' : P →L[ℝ] F}
    (hf : HasFDerivAt f D (c p)) (hD : Function.Injective D)
    (hp : p ∈ S) (hS : UniqueDiffWithinAt ℝ S p) (hG : HasFDerivWithinAt G G' S p)
    (hc : Tendsto c (𝓝[S] p) (𝓝 (c p))) (hfc : (f ∘ c) =ᶠ[𝓝[S] p] G) :
    ∃ φ' : P →L[ℝ] E, HasFDerivWithinAt c φ' S p ∧ G' = D.comp φ' := by
  obtain ⟨g', hg'⟩ := (D : E →ₗ[ℝ] F).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hD)
  obtain ⟨L, hL⟩ : ∃ L : F →L[ℝ] E, Function.LeftInverse L D :=
    ⟨LinearMap.toContinuousLinearMap g', fun w => by simpa using LinearMap.congr_fun hg' w⟩
  have hc' : Tendsto c (𝓝[S] p) (𝓝[Set.univ] (c p)) := by
    rw [nhdsWithin_univ]
    exact hc
  have hcd : HasFDerivWithinAt c (L.comp G') S p :=
    HasFDerivWithinAt.of_comp_of_leftInverse hc' hf.hasFDerivWithinAt hG hfc hL hp
  have hcomp : HasFDerivWithinAt (f ∘ c) (D.comp (L.comp G')) S p :=
    hf.comp_hasFDerivWithinAt p hcd
  have hG2 : HasFDerivWithinAt G (D.comp (L.comp G')) S p :=
    hcomp.congr_of_eventuallyEq hfc.symm (hfc.eq_of_nhdsWithin hp).symm
  exact ⟨L.comp G', hcd, hS.eq hG hG2⟩

theorem normSum_ne_zero'' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  simpa only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, ne_eq,
    Complex.ofReal_eq_zero] using hp.ne'

/-- A holomorphic lift composed with `projPt` is real differentiable at every point of its domain. -/
theorem holLift_differentiableAt {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : HolLiftInto X U g) {u : HChartSpace d}
    (hu : u ∈ U) : DifferentiableAt ℝ (fun t => projPt (g t)) u := by
  obtain ⟨hU, hgd, hnz⟩ := hg
  have hgC : DifferentiableAt ℂ g u := (hgd u hu).differentiableAt (hU.mem_nhds hu)
  have hgR : DifferentiableAt ℝ g u := hgC.restrictScalars ℝ
  have hcoord : ∀ i, DifferentiableAt ℝ (fun t => g t i) u := fun i => differentiableAt_pi.1 hgR i
  have hstar : ∀ i, DifferentiableAt ℝ (fun t => star (g t i)) u := fun i => (hcoord i).star
  refine differentiableAt_pi.2 (fun ij => ?_)
  have hnum : DifferentiableAt ℝ (fun t => g t ij.1 * star (g t ij.2)) u :=
    (hcoord ij.1).mul (hstar ij.2)
  have hden : DifferentiableAt ℝ (fun t => ∑ k, g t k * star (g t k)) u :=
    DifferentiableAt.fun_sum (fun k _ => (hcoord k).mul (hstar k))
  have hne : (fun t => ∑ k, g t k * star (g t k)) u ≠ 0 := normSum_ne_zero'' (hnz u hu).1
  have hfun : (fun t => projPt (g t) ij) =
      (fun t => g t ij.1 * star (g t ij.2)) * (fun t => ∑ k, g t k * star (g t k))⁻¹ := by
    funext t
    show g t ij.1 * star (g t ij.2) / (∑ k, g t k * star (g t k)) =
      (g t ij.1 * star (g t ij.2)) * (∑ k, g t k * star (g t k))⁻¹
    exact div_eq_mul_inv _ _
  have hprod := hnum.mul (hden.inv hne)
  rw [← hfun] at hprod
  exact hprod

/-- Every point of the affine parameter simplex comes from a barycentric point. -/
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

theorem interior_paramSimplex_nonempty (j : ℕ) : (interior (stdSimplex j)).Nonempty := by
  have hopen : IsOpen ((⋂ i : Fin j, {u : Param j | 0 < u i}) ∩ {u : Param j | ∑ i, u i < 1}) := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
    · exact isOpen_lt (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
  have hsub : ((⋂ i : Fin j, {u : Param j | 0 < u i}) ∩ {u : Param j | ∑ i, u i < 1}) ⊆
      stdSimplex j := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := hu
    have hu2' : ∑ i, u i < 1 := hu2
    exact ⟨fun i => le_of_lt (Set.mem_iInter.mp hu1 i), le_of_lt hu2'⟩
  have hmem : (fun _ : Fin j => 1 / ((j : ℝ) + 1)) ∈
      ((⋂ i : Fin j, {u : Param j | 0 < u i}) ∩ {u : Param j | ∑ i, u i < 1}) := by
    refine ⟨Set.mem_iInter.mpr (fun i => ?_), ?_⟩
    · show (0 : ℝ) < 1 / ((j : ℝ) + 1)
      positivity
    · show ∑ _i : Fin j, 1 / ((j : ℝ) + 1) < 1
      have h1 : ∑ _i : Fin j, 1 / ((j : ℝ) + 1) = (j : ℝ) / ((j : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
      rw [h1, div_lt_one (by positivity)]
      linarith
  exact ⟨_, interior_maximal hsub hopen hmem⟩

theorem uniqueDiffOn_paramSimplex (j : ℕ) : UniqueDiffOn ℝ (stdSimplex j) :=
  uniqueDiffOn_convex (convex_paramSimplex j) (interior_paramSimplex_nonempty j)

/-- In a chart of `SmoothProj`, the continuous inverse really inverts the chart on `X ∩ V`. -/
theorem chart_inverse_spec {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {V : Set (HSpace n)} {g : HChartSpace d → (Fin (n + 1) → ℂ)} {h : HSpace n → HChartSpace d}
    (himg : (fun u => projPt (g u)) '' U = X ∩ V) (hh : ∀ u ∈ U, h (projPt (g u)) = u)
    {y : HSpace n} (hy : y ∈ X ∩ V) : h y ∈ U ∧ projPt (g (h y)) = y := by
  rw [← himg] at hy
  obtain ⟨u, hu, hy'⟩ := hy
  have hy'' : projPt (g u) = y := hy'
  subst hy''
  rw [hh u hu]
  exact ⟨hu, rfl⟩

/-- TANGENCY, chart form. `G` is any map differentiable at `p` that sends the parameter simplex into X;
`(U, V, g, h)` is a chart of X in the sense of `SmoothProj` whose patch `V` contains `G p`. Then, with
`u0 = h (G p)`, the local lift `h ∘ G` is differentiable within the simplex at `p` and
`fderiv G p = fderiv (chart) u0 ∘ φ'`. Valid at EVERY point of the closed simplex. -/
theorem tangency_chart {n d j : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {V : Set (HSpace n)} {g : HChartSpace d → (Fin (n + 1) → ℂ)} {h : HSpace n → HChartSpace d}
    (hg : HolLiftInto X U g) (hV : IsOpen V)
    (himg : (fun u => projPt (g u)) '' U = X ∩ V) (hcont : ContinuousOn h (X ∩ V))
    (hh : ∀ u ∈ U, h (projPt (g u)) = u)
    (hinj : ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u))
    {G : Param j → HSpace n} {p : Param j} (hp : p ∈ stdSimplex j)
    (hGX : ∀ q ∈ stdSimplex j, G q ∈ X) (hGd : DifferentiableAt ℝ G p) (hpV : G p ∈ V) :
    h (G p) ∈ U ∧ projPt (g (h (G p))) = G p ∧
      ∃ φ' : Param j →L[ℝ] HChartSpace d,
        HasFDerivWithinAt (fun q => h (G q)) φ' (stdSimplex j) p ∧
        fderiv ℝ G p = (fderiv ℝ (fun t => projPt (g t)) (h (G p))).comp φ' := by
  have hxXV : G p ∈ X ∩ V := ⟨hGX p hp, hpV⟩
  obtain ⟨hu0, hfu0⟩ := chart_inverse_spec himg hh hxXV
  have hev : ∀ᶠ q in 𝓝[stdSimplex j] p, G q ∈ X ∩ V := by
    have h1 : ∀ᶠ q in 𝓝[stdSimplex j] p, q ∈ stdSimplex j := eventually_mem_nhdsWithin
    have h2 : ∀ᶠ q in 𝓝[stdSimplex j] p, G q ∈ V :=
      (hGd.continuousAt.tendsto.eventually (hV.eventually_mem hpV)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, h2] with q hq1 hq2
    exact ⟨hGX q hq1, hq2⟩
  have hG1 : Tendsto G (𝓝[stdSimplex j] p) (𝓝[X ∩ V] (G p)) :=
    tendsto_nhdsWithin_iff.2 ⟨hGd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hev⟩
  have hc : Tendsto (fun q => h (G q)) (𝓝[stdSimplex j] p) (𝓝 (h (G p))) :=
    (hcont (G p) hxXV).tendsto.comp hG1
  have hfc : ((fun t => projPt (g t)) ∘ (fun q => h (G q))) =ᶠ[𝓝[stdSimplex j] p] G := by
    filter_upwards [hev] with q hq
    exact (chart_inverse_spec himg hh hq).2
  have hf : HasFDerivAt (fun t => projPt (g t)) (fderiv ℝ (fun t => projPt (g t)) (h (G p)))
      (h (G p)) := (holLift_differentiableAt hg hu0).hasFDerivAt
  obtain ⟨φ', hφ, hEq⟩ := fderiv_factor_of_local_lift (c := fun q => h (G q)) hf (hinj _ hu0) hp
    (uniqueDiffOn_paramSimplex j p hp) hGd.hasFDerivAt.hasFDerivWithinAt hc hfc
  exact ⟨hu0, hfu0, φ', hφ, hEq⟩

/-- TANGENCY for a smooth simplex in a smooth projective X: at every point `p` of the closed parameter
simplex there are a holomorphic lift `g` into X (a chart), a chart point `u0` over `simplexExtension s p`
and a real linear map `φ'` with `d(simplexExtension s)_p = d(chart)_{u0} ∘ φ'`. -/
theorem tangency {n d j : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s) (hsX : ∀ t, s t ∈ X)
    {p : Param j} (hp : p ∈ stdSimplex j) :
    ∃ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)) (u0 : HChartSpace d),
      HolLiftInto X U g ∧ u0 ∈ U ∧ projPt (g u0) = simplexExtension s p ∧
      ∃ φ' : Param j →L[ℝ] HChartSpace d, ∀ v : Param j,
        fderiv ℝ (simplexExtension s) p v = fderiv ℝ (fun t => projPt (g t)) u0 (φ' v) := by
  obtain ⟨hGr, hG⟩ := simplexExtension_spec' hs
  have hGX : ∀ q ∈ stdSimplex j, simplexExtension s q ∈ X := by
    intro q hq
    obtain ⟨t, ht⟩ := param_exists_bary hq
    rw [← ht, hG t]
    exact hsX t
  obtain ⟨-, -, hch⟩ := hX
  obtain ⟨U, V, g, h, hg, hV, hxV, himg, hcont, hh, hinj⟩ := hch _ (hGX p hp)
  obtain ⟨hu0, hfu0, φ', -, hEq⟩ := tangency_chart hg hV himg hcont hh hinj hp hGX
    ((hGr 1).differentiable (by norm_num) p) hxV
  exact ⟨U, g, h (simplexExtension s p), hg, hu0, hfu0, φ',
    fun v => congrArg (fun T : Param j →L[ℝ] HSpace n => T v) hEq⟩

/-- The integrand of `simplexPeriod ω s` at a point of the simplex is the chart pullback of `ω` evaluated
on chart-space vectors: it only depends on `ω` restricted to the image of the chart derivative. -/
theorem simplexPeriod_integrand_through_chart {n d j : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s)
    (hsX : ∀ t, s t ∈ X) {p : Param j} (hp : p ∈ stdSimplex j) :
    ∃ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)) (u0 : HChartSpace d)
      (w : Fin j → HChartSpace d), HolLiftInto X U g ∧ u0 ∈ U ∧
      ∀ ω : AmbientForm (HSpace n) j,
        ω (simplexExtension s p)
            (fun i => fderiv ℝ (simplexExtension s) p (Pi.single i (1 : ℝ))) =
          ω (projPt (g u0)) (fun i => fderiv ℝ (fun t => projPt (g t)) u0 (w i)) := by
  obtain ⟨U, g, u0, hg, hu0, hx, φ', hv⟩ := tangency hX hs hsX hp
  refine ⟨U, g, u0, fun i => φ' (Pi.single i (1 : ℝ)), hg, hu0, fun ω => ?_⟩
  have e : (fun i : Fin j => fderiv ℝ (simplexExtension s) p (Pi.single i (1 : ℝ))) =
      fun i => fderiv ℝ (fun t => projPt (g t)) u0 (φ' (Pi.single i (1 : ℝ))) :=
    funext (fun i => hv _)
  rw [e, hx]

/-- A form closed along X (in the sense of PLAN2's S2 hypothesis) has `dω` with zero period on every
smooth simplex in X. -/
theorem simplexPeriod_extDeriv_eq_zero_of_closedOn {n d j : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) (ω : AmbientForm (HSpace n) j)
    (hcl : ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)),
      HolLiftInto X U g → ∀ u ∈ U, ∀ v : Fin (j + 1) → HChartSpace d,
        extDeriv ω (projPt (g u)) (fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)) = 0)
    (s : Simplex (j + 1) (HSpace n)) (hs : IsSmoothSimplex s) (hsX : ∀ t, s t ∈ X) :
    simplexPeriod (fun x => extDeriv ω x) s = 0 := by
  have hI : ∀ p ∈ stdSimplex (j + 1), extDeriv ω (simplexExtension s p)
      (fun i => fderiv ℝ (simplexExtension s) p (Pi.single i (1 : ℝ))) = 0 := by
    intro p hp
    obtain ⟨U, g, u0, w, hg, hu0, hω⟩ := simplexPeriod_integrand_through_chart hX hs hsX hp
    have h1 := hω (fun x => extDeriv ω x)
    have h2 := hcl U g hg u0 hu0 w
    exact h1.trans h2
  unfold simplexPeriod
  exact setIntegral_eq_zero_of_forall_eq_zero hI

/-- S2 minus S1: for a form closed along X, `period (dω) b = 0` for every smooth chain b in X.
Together with Stokes S1 (`period ω (∂b) = period (dω) b`, not proved here) this is S2. -/
theorem period_extDeriv_eq_zero_of_closedOn {n d j : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) (ω : AmbientForm (HSpace n) j)
    (hcl : ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)),
      HolLiftInto X U g → ∀ u ∈ U, ∀ v : Fin (j + 1) → HChartSpace d,
        extDeriv ω (projPt (g u)) (fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)) = 0)
    (b : Chain (j + 1) (HSpace n)) (hbX : ChainIn X b) (hb : IsSmoothChain b) :
    period (fun x => extDeriv ω x) b = 0 := by
  unfold period Finsupp.sum
  refine Finset.sum_eq_zero (fun s hs => ?_)
  have hne : b s ≠ 0 := Finsupp.mem_support_iff.mp hs
  show ((b s : ℚ) : ℂ) * simplexPeriod (fun x => extDeriv ω x) s = 0
  rw [simplexPeriod_extDeriv_eq_zero_of_closedOn hX ω hcl s (hb s hne) (hbX s hne), mul_zero]

/-- The same for the statement's own test forms: `dη` has zero period on smooth (2k+1)-chains in X. -/
theorem period_extDeriv_offDiagonal_eq_zero {n d k : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {η : AmbientForm (HSpace n) (2 * k)} (hη : OffDiagonalTest X d k η)
    (b : Chain (2 * k + 1) (HSpace n)) (hbX : ChainIn X b) (hb : IsSmoothChain b) :
    period (fun x => extDeriv η x) b = 0 := by
  obtain ⟨-, a, c, -, -, hall⟩ := hη
  refine period_extDeriv_eq_zero_of_closedOn hX η ?_ b hbX hb
  intro U g hg u hu v
  obtain ⟨hclosed, -⟩ := hall U g hg u hu
  exact hclosed v

/-- Top degree (d = k): every off-diagonal test form has zero period on every smooth simplex in X. -/
theorem simplexPeriod_offDiagonal_top_eq_zero {n k : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n k X) {η : AmbientForm (HSpace n) (2 * k)} (hη : OffDiagonalTest X k k η)
    (s : Simplex (2 * k) (HSpace n)) (hs : IsSmoothSimplex s) (hsX : ∀ t, s t ∈ X) :
    simplexPeriod η s = 0 := by
  have hI : ∀ p ∈ stdSimplex (2 * k), η (simplexExtension s p)
      (fun i => fderiv ℝ (simplexExtension s) p (Pi.single i (1 : ℝ))) = 0 := by
    intro p hp
    obtain ⟨U, g, u0, w, hg, hu0, hω⟩ := simplexPeriod_integrand_through_chart hX hs hsX hp
    exact (hω η).trans (offDiagonalTest_vanish_top hη hg hu0 w)
  unfold simplexPeriod
  exact setIntegral_eq_zero_of_forall_eq_zero hI

/-- Top degree (d = k): the period hypothesis of `main` is automatic for smooth chains in X. -/
theorem period_offDiagonal_top_eq_zero {n k : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n k X) {η : AmbientForm (HSpace n) (2 * k)} (hη : OffDiagonalTest X k k η)
    (c : Chain (2 * k) (HSpace n)) (hcX : ChainIn X c) (hc : IsSmoothChain c) :
    period η c = 0 := by
  unfold period Finsupp.sum
  refine Finset.sum_eq_zero (fun s hs => ?_)
  have hne : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  show ((c s : ℚ) : ℂ) * simplexPeriod η s = 0
  rw [simplexPeriod_offDiagonal_top_eq_zero hX hη s (hc s hne) (hcX s hne), mul_zero]

end Tangency

/-! ## Chain API and the conclusion predicate (copied verbatim from the CHECKED scratch-api.lean) -/

section ChainAPI
variable {E : Type*} [TopologicalSpace E]

theorem chainIn_zero {k : ℕ} (X : Set E) : ChainIn X (0 : Chain k E) := by
  intro s hs
  exact absurd rfl hs

theorem chainIn_add {k : ℕ} {X : Set E} {c d : Chain k E} (hc : ChainIn X c)
    (hd : ChainIn X d) : ChainIn X (c + d) := by
  intro s hs t
  by_cases h : c s = 0
  · have h' : d s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact hd s h' t
  · exact hc s h t

end ChainAPI

section MainCases

/-- The conclusion of `main`, as a predicate. -/
def HodgeConcl (n k : ℕ) (X : Set (HSpace n)) (c : Chain (2 * k) (HSpace n)) : Prop :=
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

/-- The conclusion only depends on the homology class of c in X. -/
theorem hodgeConcl_of_homologous {n k : ℕ} {X : Set (HSpace n)} {c c' : Chain (2 * k) (HSpace n)}
    (b : Chain (2 * k + 1) (HSpace n)) (hbX : ChainIn X b) (hbc : boundary (2 * k) b = c - c')
    (h : HodgeConcl n k X c') : HodgeConcl n k X c := by
  obtain ⟨Y, hYX, hY, a, haY, ha, b', hb'X, hb'⟩ := h
  refine ⟨Y, hYX, hY, a, haY, ha, b + b', chainIn_add hbX hb'X, ?_⟩
  rw [map_add, hbc, hb']
  abel

end MainCases

/-! ## Invariance of the period hypothesis under smooth homology (hodge-invariance)

Nothing here proves the Hodge conjecture. Stokes' theorem in general degree enters ONLY as the explicit
hypothesis `StokesAt n j` / `StokesAll` below (never a sorry, never an axiom). Stokes in degrees 0 and 1 is
discharged from the CHECKED `period_boundary_deg0` / `period_boundary_deg1`. -/

section Invariance

/-- Stokes' theorem for the statement's `period`, in one ambient space `HSpace n` and one form degree `j`:
smooth `j`-forms, smooth `(j+1)`-chains. Same shape as `period_boundary_deg0` (`j = 0`, `Chain 1`, which is
`Chain (0 + 1)` up to defeq) and `period_boundary_deg1` (`j = 1`, written there as `Chain (1 + 1)`). -/
def StokesAt (n j : ℕ) : Prop :=
  ∀ ω : AmbientForm (HSpace n) j, (∀ r : ℕ, ContDiff ℝ r ω) →
    ∀ b : Chain (j + 1) (HSpace n), IsSmoothChain b →
      period ω (boundary j b) = period (fun x => extDeriv ω x) b

/-- Stokes' theorem for `period` in every ambient space and every degree (the brief's `StokesAll`). -/
def StokesAll : Prop :=
  ∀ (n j : ℕ) (ω : AmbientForm (HSpace n) j), (∀ r : ℕ, ContDiff ℝ r ω) →
    ∀ b : Chain (j + 1) (HSpace n), IsSmoothChain b →
      period ω (boundary j b) = period (fun x => extDeriv ω x) b

theorem stokesAll_iff : StokesAll ↔ ∀ n j : ℕ, StokesAt n j := Iff.rfl

theorem stokesAt_of_stokesAll (hS : StokesAll) (n j : ℕ) : StokesAt n j := by
  unfold StokesAll at hS
  unfold StokesAt
  exact hS n j

/-- The period hypothesis of `main`, as a predicate (definitionally the hypothesis in `main`). -/
def PeriodHyp (n d k : ℕ) (X : Set (HSpace n)) (c : Chain (2 * k) (HSpace n)) : Prop :=
  ∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0

/-- Core identity: smoothly homologous chains in X have the same period against every test form of
`main`. Uses Stokes in degree `2k` only. -/
theorem period_eq_of_homologous {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (hS : StokesAt n (2 * k)) {c c' : Chain (2 * k) (HSpace n)}
    (b : Chain (2 * k + 1) (HSpace n)) (hbX : ChainIn X b) (hb : IsSmoothChain b)
    (hbc : boundary (2 * k) b = c - c')
    {ω : AmbientForm (HSpace n) (2 * k)} (hω : OffDiagonalTest X d k ω) :
    period ω c = period ω c' := by
  have hω' := hω
  obtain ⟨hsm, -⟩ := hω'
  have hS' := hS
  unfold StokesAt at hS'
  have hstokes : period ω (boundary (2 * k) b) = period (fun x => extDeriv ω x) b :=
    hS' ω hsm b hb
  have h1 : period ω (c - c') = 0 := by
    rw [← hbc, hstokes]
    exact period_extDeriv_offDiagonal_eq_zero hX hω b hbX hb
  rw [period_sub] at h1
  exact sub_eq_zero.mp h1

/-- (1) The period hypothesis of `main` is invariant under smooth homology in X, given Stokes in degree 2k.
No smoothness or cycle condition on `c`, `c'` is needed for this direction of the argument; the smooth
chain `b` in X is what carries the content (non-smooth chains have junk period 0). -/
theorem periodHyp_of_homologous {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (hS : StokesAt n (2 * k)) {c c' : Chain (2 * k) (HSpace n)}
    (b : Chain (2 * k + 1) (HSpace n)) (hbX : ChainIn X b) (hb : IsSmoothChain b)
    (hbc : boundary (2 * k) b = c - c') :
    PeriodHyp n d k X c ↔ PeriodHyp n d k X c' := by
  unfold PeriodHyp
  constructor
  · intro h ω hω
    rw [← period_eq_of_homologous hX hS b hbX hb hbc hω]
    exact h ω hω
  · intro h ω hω
    rw [period_eq_of_homologous hX hS b hbX hb hbc hω]
    exact h ω hω

/-- (1), in the brief's form: under `StokesAll`, for smooth 2k-cycles `c`, `c'` in X with
`c - c' = ∂b` for a smooth chain `b` in X, `c` satisfies the period hypothesis of `main` iff `c'` does.
(The cycle / smoothness / support hypotheses on `c`, `c'` are carried for the reader; the proof does not
use them.) -/
theorem periodHyp_of_homologous_all (hS : StokesAll) {n d k : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {c c' : Chain (2 * k) (HSpace n)}
    (_hcX : ChainIn X c) (_hc : IsSmoothChain c) (_hcy : IsCycle c)
    (_hc'X : ChainIn X c') (_hc' : IsSmoothChain c') (_hc'y : IsCycle c')
    (b : Chain (2 * k + 1) (HSpace n)) (hbX : ChainIn X b) (hb : IsSmoothChain b)
    (hbc : boundary (2 * k) b = c - c') :
    (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) ↔
      (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c' = 0) :=
  periodHyp_of_homologous hX (stokesAt_of_stokesAll hS n (2 * k)) b hbX hb hbc

/-- (2) For fixed X, d, k: if every smooth 2k-cycle in X is smoothly homologous in X to a smooth 2k-cycle
in X belonging to the family `R`, and `main`'s conclusion holds for the members of `R` that satisfy the
period hypothesis, then `main`'s conclusion holds for every smooth 2k-cycle in X satisfying the period
hypothesis. Needs Stokes in degree 2k only. -/
theorem main_reduces_to_representatives {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (hS : StokesAt n (2 * k)) (R : Set (Chain (2 * k) (HSpace n)))
    (hrep : ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
      ∃ c' ∈ R, ChainIn X c' ∧ IsSmoothChain c' ∧ IsCycle c' ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ IsSmoothChain b ∧
          boundary (2 * k) b = c - c')
    (hR : ∀ c' ∈ R, ChainIn X c' → IsSmoothChain c' → IsCycle c' →
      PeriodHyp n d k X c' → HodgeConcl n k X c') :
    ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
      PeriodHyp n d k X c → HodgeConcl n k X c := by
  intro c hcX hcs hcy hper
  obtain ⟨c', hc'R, hc'X, hc's, hc'y, b, hbX, hb, hbc⟩ := hrep c hcX hcs hcy
  have hper' : PeriodHyp n d k X c' := (periodHyp_of_homologous hX hS b hbX hb hbc).1 hper
  exact hodgeConcl_of_homologous b hbX hbc (hR c' hc'R hc'X hc's hc'y hper')

/-- (2), global form, stated against `main`'s literal text: under `StokesAll`, `main` follows from its
restriction to any choice of representative families (one per X, k). -/
theorem main_of_representatives (hS : StokesAll)
    (H : ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
      ∃ R : Set (Chain (2 * k) (HSpace n)),
        (∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
          ∃ c' ∈ R, ChainIn X c' ∧ IsSmoothChain c' ∧ IsCycle c' ∧
            ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ IsSmoothChain b ∧
              boundary (2 * k) b = c - c') ∧
        (∀ c' ∈ R, ChainIn X c' → IsSmoothChain c' → IsCycle c' →
          PeriodHyp n d k X c' → HodgeConcl n k X c')) :
    ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, k ≤ d →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  intro n d X hX k hk c hcX hcs hcy hper
  obtain ⟨R, hrep, hR⟩ := H n d X hX k hk
  exact main_reduces_to_representatives hX (stokesAt_of_stokesAll hS n (2 * k)) R hrep hR
    c hcX hcs hcy hper

/-- (3) Stokes in degree 0, discharged from the CHECKED `period_boundary_deg0`. -/
theorem stokesAt_zero (n : ℕ) : StokesAt n 0 := by
  unfold StokesAt
  intro ω hω b hb
  exact period_boundary_deg0 ω hω b hb

/-- (3) Stokes in degree 1, discharged from the CHECKED `period_boundary_deg1`. -/
theorem stokesAt_one (n : ℕ) : StokesAt n 1 := by
  unfold StokesAt
  intro ω hω b hb
  exact period_boundary_deg1 ω hω b hb

theorem stokesAt_two_mul_zero (n : ℕ) : StokesAt n (2 * 0) := by
  first
    | exact stokesAt_zero n
    | (rw [Nat.mul_zero]; exact stokesAt_zero n)
    | simpa using stokesAt_zero n

/-- (3) The k = 0 instance of (1), with NO Stokes hypothesis. -/
theorem periodHyp_of_homologous_k0 {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {c c' : Chain (2 * 0) (HSpace n)}
    (b : Chain (2 * 0 + 1) (HSpace n)) (hbX : ChainIn X b) (hb : IsSmoothChain b)
    (hbc : boundary (2 * 0) b = c - c') :
    PeriodHyp n d 0 X c ↔ PeriodHyp n d 0 X c' :=
  periodHyp_of_homologous hX (stokesAt_two_mul_zero n) b hbX hb hbc

/-- Honesty check on (3): for k = 0 the period hypothesis is VACUOUSLY true (a + b = 0 forces a = b = 0,
contradicting a ≠ b), so `periodHyp_of_homologous_k0` only tests the interface, not mathematics. -/
theorem periodHyp_k0_vacuous {n d : ℕ} (X : Set (HSpace n)) (c : Chain (2 * 0) (HSpace n)) :
    PeriodHyp n d 0 X c := by
  unfold PeriodHyp
  intro ω hω
  obtain ⟨-, a, b, hab, hne, -⟩ := hω
  exfalso
  apply hne
  omega

/-- Sanity: the empty bounding chain. With b = 0, `c - c' = 0`; (1) then needs no Stokes at all. -/
theorem periodHyp_of_homologous_zero {n d k : ℕ} (X : Set (HSpace n))
    {c c' : Chain (2 * k) (HSpace n)} (hcc : c - c' = 0) :
    PeriodHyp n d k X c ↔ PeriodHyp n d k X c' := by
  rw [sub_eq_zero.mp hcc]

end Invariance

/-! ## Stokes in all degrees: sections StokesParam and StokesGen copied verbatim from the CHECKED stokes-gen.lean
(lines 274-1368), minus its second copies of `param_exists_bary` and `convex_paramSimplex`, which are
already defined above in section Tangency with identical proofs. -/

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

/-! ## Unconditional invariance (hodge-invariance2)

Nothing here proves the Hodge conjecture. The checked general Stokes theorem `period_boundary`
(section StokesGen above, no hypothesis) discharges `StokesAll`, hence every `StokesAt n j`, so the
homology-invariance results of section Invariance hold with no Stokes hypothesis. -/

section InvarianceFinal

/-- Stokes for `period` in every ambient space and every degree, proved (from `period_boundary`). -/
theorem stokesAll_proved : StokesAll := by
  intro n j ω hω b hb
  exact period_boundary ω hω b hb

/-- (1), unconditional: `periodHyp_of_homologous` with the `StokesAt n (2 * k)` hypothesis removed. -/
theorem periodHyp_of_homologous_uncond {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {c c' : Chain (2 * k) (HSpace n)}
    (b : Chain (2 * k + 1) (HSpace n)) (hbX : ChainIn X b) (hb : IsSmoothChain b)
    (hbc : boundary (2 * k) b = c - c') :
    PeriodHyp n d k X c ↔ PeriodHyp n d k X c' :=
  periodHyp_of_homologous hX (stokesAt_of_stokesAll stokesAll_proved n (2 * k)) b hbX hb hbc

/-- (2), unconditional: `main_of_representatives` with the `StokesAll` hypothesis removed. -/
theorem main_of_representatives_uncond
    (H : ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
      ∃ R : Set (Chain (2 * k) (HSpace n)),
        (∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
          ∃ c' ∈ R, ChainIn X c' ∧ IsSmoothChain c' ∧ IsCycle c' ∧
            ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ IsSmoothChain b ∧
              boundary (2 * k) b = c - c') ∧
        (∀ c' ∈ R, ChainIn X c' → IsSmoothChain c' → IsCycle c' →
          PeriodHyp n d k X c' → HodgeConcl n k X c')) :
    ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, k ≤ d →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a :=
  main_of_representatives stokesAll_proved H

end InvarianceFinal

end OMA.S_wp_hodge_conjecture

#print axioms OMA.S_wp_hodge_conjecture.stokesAll_proved
#print axioms OMA.S_wp_hodge_conjecture.periodHyp_of_homologous_uncond
#print axioms OMA.S_wp_hodge_conjecture.main_of_representatives_uncond
#print axioms OMA.S_wp_hodge_conjecture.period_boundary
#print axioms OMA.S_wp_hodge_conjecture.periodHyp_of_homologous
#print axioms OMA.S_wp_hodge_conjecture.main_of_representatives
