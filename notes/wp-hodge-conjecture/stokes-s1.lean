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

end OMA.S_wp_hodge_conjecture

#print axioms OMA.S_wp_hodge_conjecture.period_boundary_deg1
#print axioms OMA.S_wp_hodge_conjecture.stokes1_simplex
#print axioms OMA.S_wp_hodge_conjecture.green_tri
#print axioms OMA.S_wp_hodge_conjecture.period_boundary_deg0
