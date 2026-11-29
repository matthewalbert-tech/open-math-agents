import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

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

end OMA.S_wp_hodge_conjecture
