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

end OMA.S_wp_hodge_conjecture

#print axioms OMA.S_wp_hodge_conjecture.period_boundary_deg0
#print axioms OMA.S_wp_hodge_conjecture.simplexPeriod_extDeriv_deg1
