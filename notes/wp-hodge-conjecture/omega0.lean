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
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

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


/-! ## hodge-omega0, stage 1: the test form ω₀ on HSpace 8 and its smoothness

Paper: OMEGA0-NOTES.md. For a Weierstrass cubic F(X,Y,Z) = Y²Z − 4X³ + g₂XZ² + g₃Z³ write ∇F = `gF`.
For a 3×3 matrix Q with columns q_c put
  Num(Q)(ζ) = Σ_c Σ_r (conj ∇F(q_c) × q_c)_r · ζ(r,c),
  Den(Q)    = Σ_c |∇F(q_c)|² + |tr Q − 1|²        (`cubicDen`; the "Gap" is only |tr Q − 1|²),
  Ω̃(Q)(ζ)  = Num(Q)(ζ) / Den(Q)                   (`cubicCoef` are the coefficients).
Den(Q) ≠ 0 for EVERY Q when g₂³ − 27g₃² ≠ 0 (`cubicDen_ne_zero`): if Den = 0 then ∇F vanishes on every
column, so every column is 0 (the cubic is nonsingular, `gF_eq_zero_imp`), so tr Q = 0 and |tr Q − 1|² = 1.
The two 1-forms on HSpace 8 are Ω̃₁ ∘ tr₂ and Ω̃₂ ∘ tr₁ (partial traces through the Segre index `e`), and
  ω₀(P)(v₀, v₁) = α₁(P)(v₀) α₂(P)(v₁) − α₁(P)(v₁) α₂(P)(v₀)      (`omega0_apply`). -/

noncomputable section Omega0

/-- The gradient (∂F/∂X, ∂F/∂Y, ∂F/∂Z) of F = Y²Z − 4X³ + g₂XZ² + g₃Z³ (coordinates 0, 1, 2 = X, Y, Z). -/
def gF (g₂ g₃ : ℂ) (q : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![-12 * q 0 ^ 2 + g₂ * q 2 ^ 2, 2 * q 1 * q 2, q 1 ^ 2 + 2 * g₂ * q 0 * q 2 + 3 * g₃ * q 2 ^ 2]

/-- The Weierstrass cubic itself (only used for the Euler sanity check below). -/
def cubicF (g₂ g₃ : ℂ) (q : Fin 3 → ℂ) : ℂ :=
  q 1 ^ 2 * q 2 - 4 * q 0 ^ 3 + g₂ * q 0 * q 2 ^ 2 + g₃ * q 2 ^ 3

/-- Sanity check that `gF` is the gradient: Euler's identity Σ qᵢ ∂ᵢF = 3F. -/
theorem euler_cubicF (g₂ g₃ : ℂ) (q : Fin 3 → ℂ) :
    q 0 * gF g₂ g₃ q 0 + q 1 * gF g₂ g₃ q 1 + q 2 * gF g₂ g₃ q 2 = 3 * cubicF g₂ g₃ q := by
  have h0 : gF g₂ g₃ q 0 = -12 * q 0 ^ 2 + g₂ * q 2 ^ 2 := rfl
  have h1 : gF g₂ g₃ q 1 = 2 * q 1 * q 2 := rfl
  have h2 : gF g₂ g₃ q 2 = q 1 ^ 2 + 2 * g₂ * q 0 * q 2 + 3 * g₃ * q 2 ^ 2 := rfl
  rw [h0, h1, h2, cubicF]
  ring

/-- The complex (bilinear, no conjugation) cross product on ℂ³. -/
def cross3 (a q : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![a 1 * q 2 - a 2 * q 1, a 2 * q 0 - a 0 * q 2, a 0 * q 1 - a 1 * q 0]

/-- The column of a 3×3 matrix. -/
def col3 (Q : Fin 3 → Fin 3 → ℂ) (c : Fin 3) : Fin 3 → ℂ := fun r => Q r c

/-- Den(Q) = Σ_c |∇F(q_c)|² + |tr Q − 1|², written with `w * star w`. -/
def cubicDen (g₂ g₃ : ℂ) (Q : Fin 3 → Fin 3 → ℂ) : ℂ :=
  (∑ c, ∑ i, gF g₂ g₃ (col3 Q c) i * star (gF g₂ g₃ (col3 Q c) i)) +
    (∑ r, Q r r - 1) * star (∑ r, Q r r - 1)

/-- The coefficients of Ω̃(Q): Ω̃(Q)(ζ) = Σ_{r,c} cubicCoef Q r c · ζ(r,c). -/
noncomputable def cubicCoef (g₂ g₃ : ℂ) (Q : Fin 3 → Fin 3 → ℂ) (r c : Fin 3) : ℂ :=
  cross3 (fun i => star (gF g₂ g₃ (col3 Q c) i)) (col3 Q c) r / cubicDen g₂ g₃ Q

/-- A nonsingular Weierstrass cubic (g₂³ − 27g₃² ≠ 0) has no nonzero common zero of its partials. -/
theorem gF_eq_zero_imp {g₂ g₃ : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) {q : Fin 3 → ℂ}
    (h : ∀ i, gF g₂ g₃ q i = 0) : q = 0 := by
  have h0 : -12 * q 0 ^ 2 + g₂ * q 2 ^ 2 = 0 := h 0
  have h1 : 2 * q 1 * q 2 = 0 := h 1
  have h2 : q 1 ^ 2 + 2 * g₂ * q 0 * q 2 + 3 * g₃ * q 2 ^ 2 = 0 := h 2
  by_cases hz : q 2 = 0
  · have hx2 : q 0 ^ 2 = 0 := by
      rw [hz] at h0
      linear_combination (-1 / 12 : ℂ) * h0
    have hx : q 0 = 0 := by
      first
      | exact (pow_eq_zero_iff two_ne_zero).mp hx2
      | exact pow_eq_zero hx2
      | simpa using hx2
    have hy2 : q 1 ^ 2 = 0 := by
      rw [hz] at h2
      linear_combination h2
    have hy : q 1 = 0 := by
      first
      | exact (pow_eq_zero_iff two_ne_zero).mp hy2
      | exact pow_eq_zero hy2
      | simpa using hy2
    funext i
    fin_cases i
    · first | exact hx | simpa using hx
    · first | exact hy | simpa using hy
    · first | exact hz | simpa using hz
  · exfalso
    have hq1 : q 1 = 0 := by
      have h1' : (2 * q 1) * q 2 = 0 := h1
      rcases mul_eq_zero.mp h1' with h | h
      · have h2' : (2 : ℂ) ≠ 0 := two_ne_zero
        exact (mul_eq_zero.mp h).resolve_left h2'
      · exact absurd h hz
    have key : (g₂ ^ 3 - 27 * g₃ ^ 2) * q 2 ^ 3 = 0 := by
      linear_combination g₂ ^ 2 * q 2 * h0 + 3 * (2 * g₂ * q 0 - 3 * g₃ * q 2) * h2 -
        3 * (2 * g₂ * q 0 - 3 * g₃ * q 2) * q 1 * hq1
    have h3 : q 2 ^ 3 = 0 := (mul_eq_zero.mp key).resolve_left hΔ
    apply hz
    first
    | exact (pow_eq_zero_iff (by norm_num)).mp h3
    | exact pow_eq_zero h3
    | simpa using h3

/-- **Den + Gap > 0** (here: ≠ 0) for every 3×3 matrix, for a nonsingular cubic. -/
theorem cubicDen_ne_zero {g₂ g₃ : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) (Q : Fin 3 → Fin 3 → ℂ) :
    cubicDen g₂ g₃ Q ≠ 0 := by
  have hcast : cubicDen g₂ g₃ Q =
      (((∑ c, ∑ i, Complex.normSq (gF g₂ g₃ (col3 Q c) i)) +
        Complex.normSq (∑ r, Q r r - 1) : ℝ) : ℂ) := by
    first
    | simp only [cubicDen, Complex.star_def, Complex.mul_conj, Complex.ofReal_add, Complex.ofReal_sum]
    | (simp only [cubicDen, Complex.star_def, Complex.mul_conj]; push_cast; ring)
  have hA0 : ∀ c, 0 ≤ ∑ i, Complex.normSq (gF g₂ g₃ (col3 Q c) i) :=
    fun c => Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  have hA : 0 ≤ ∑ c, ∑ i, Complex.normSq (gF g₂ g₃ (col3 Q c) i) :=
    Finset.sum_nonneg (fun c _ => hA0 c)
  have hB : 0 ≤ Complex.normSq (∑ r, Q r r - 1) := Complex.normSq_nonneg _
  rw [hcast, Ne, Complex.ofReal_eq_zero]
  intro hAB
  have hA' : ∑ c, ∑ i, Complex.normSq (gF g₂ g₃ (col3 Q c) i) = 0 := by linarith
  have hB' : Complex.normSq (∑ r, Q r r - 1) = 0 := by linarith
  have hall : ∀ c i, gF g₂ g₃ (col3 Q c) i = 0 := by
    intro c i
    have e1 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => hA0 c)).mp hA' c (Finset.mem_univ c)
    have e2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Complex.normSq_nonneg (gF g₂ g₃ (col3 Q c) i))).mp e1 i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp e2
  have hcol : ∀ c, col3 Q c = 0 := fun c => gF_eq_zero_imp hΔ (hall c)
  have htr : ∑ r, Q r r = 0 :=
    Finset.sum_eq_zero (fun r _ => congrFun (hcol r) r)
  rw [htr, zero_sub, Complex.normSq_neg, Complex.normSq_one] at hB'
  exact one_ne_zero hB'

/-! ### Smoothness helpers (all for `ContDiff ℝ n` with `n : ℕ`) -/

theorem cd_star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {f : E → ℂ}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun x => star (f x)) := by
  have h := (Complex.conjCLE.contDiff).comp hf
  have he : (fun x => star (f x)) = (Complex.conjCLE ∘ f) := by
    funext x
    first
    | rfl
    | simp [Complex.conjCLE_apply, Complex.star_def]
  rw [he]
  exact h

theorem cd_gF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (g₂ g₃ : ℂ)
    {q : E → Fin 3 → ℂ} (hq : ∀ i, ContDiff ℝ n (fun x => q x i)) :
    ∀ i, ContDiff ℝ n (fun x => gF g₂ g₃ (q x) i) := by
  intro i
  fin_cases i
  · show ContDiff ℝ n (fun x => -12 * q x 0 ^ 2 + g₂ * q x 2 ^ 2)
    exact (contDiff_const.mul ((hq 0).pow 2)).add (contDiff_const.mul ((hq 2).pow 2))
  · show ContDiff ℝ n (fun x => 2 * q x 1 * q x 2)
    exact (contDiff_const.mul (hq 1)).mul (hq 2)
  · show ContDiff ℝ n (fun x => q x 1 ^ 2 + 2 * g₂ * q x 0 * q x 2 + 3 * g₃ * q x 2 ^ 2)
    exact (((hq 1).pow 2).add ((contDiff_const.mul (hq 0)).mul (hq 2))).add
      (contDiff_const.mul ((hq 2).pow 2))

theorem cd_cross3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {a q : E → Fin 3 → ℂ} (ha : ∀ i, ContDiff ℝ n (fun x => a x i))
    (hq : ∀ i, ContDiff ℝ n (fun x => q x i)) :
    ∀ k, ContDiff ℝ n (fun x => cross3 (a x) (q x) k) := by
  intro k
  fin_cases k
  · show ContDiff ℝ n (fun x => a x 1 * q x 2 - a x 2 * q x 1)
    exact ((ha 1).mul (hq 2)).sub ((ha 2).mul (hq 1))
  · show ContDiff ℝ n (fun x => a x 2 * q x 0 - a x 0 * q x 2)
    exact ((ha 2).mul (hq 0)).sub ((ha 0).mul (hq 2))
  · show ContDiff ℝ n (fun x => a x 0 * q x 1 - a x 1 * q x 0)
    exact ((ha 0).mul (hq 1)).sub ((ha 1).mul (hq 0))

theorem cd_cubicDen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (g₂ g₃ : ℂ)
    {Q : E → Fin 3 → Fin 3 → ℂ} (hQ : ∀ r c, ContDiff ℝ n (fun x => Q x r c)) :
    ContDiff ℝ n (fun x => cubicDen g₂ g₃ (Q x)) := by
  have hg : ∀ c i, ContDiff ℝ n (fun x => gF g₂ g₃ (col3 (Q x) c) i) :=
    fun c => cd_gF (q := fun x => col3 (Q x) c) g₂ g₃ (fun r => hQ r c)
  have htr : ContDiff ℝ n (fun x => ∑ r, Q x r r - 1) :=
    (ContDiff.sum (fun r _ => hQ r r)).sub contDiff_const
  show ContDiff ℝ n (fun x =>
    (∑ c, ∑ i, gF g₂ g₃ (col3 (Q x) c) i * star (gF g₂ g₃ (col3 (Q x) c) i)) +
      (∑ r, Q x r r - 1) * star (∑ r, Q x r r - 1))
  exact (ContDiff.sum (fun c _ => ContDiff.sum (fun i _ => (hg c i).mul (cd_star (hg c i))))).add
    (htr.mul (cd_star htr))

theorem cd_cubicCoef {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {g₂ g₃ : ℂ}
    (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    {Q : E → Fin 3 → Fin 3 → ℂ} (hQ : ∀ r c, ContDiff ℝ n (fun x => Q x r c)) (r c : Fin 3) :
    ContDiff ℝ n (fun x => cubicCoef g₂ g₃ (Q x) r c) := by
  have hg : ∀ i, ContDiff ℝ n (fun x => gF g₂ g₃ (col3 (Q x) c) i) :=
    cd_gF (q := fun x => col3 (Q x) c) g₂ g₃ (fun r => hQ r c)
  have hcr : ContDiff ℝ n (fun x =>
      cross3 (fun i => star (gF g₂ g₃ (col3 (Q x) c) i)) (col3 (Q x) c) r) :=
    cd_cross3 (a := fun x i => star (gF g₂ g₃ (col3 (Q x) c) i)) (q := fun x => col3 (Q x) c)
      (fun i => cd_star (hg i)) (fun s => hQ s c) r
  have hD : ContDiff ℝ n (fun x => cubicDen g₂ g₃ (Q x)) := cd_cubicDen g₂ g₃ hQ
  have hne : ∀ x, cubicDen g₂ g₃ (Q x) ≠ 0 := fun x => cubicDen_ne_zero hΔ (Q x)
  have hinv : ContDiff ℝ n (fun x => (cubicDen g₂ g₃ (Q x))⁻¹) := by
    first
    | exact hD.inv hne
    | exact ContDiff.inv hD hne
    | exact hD.fun_inv hne
  show ContDiff ℝ n (fun x =>
    cross3 (fun i => star (gF g₂ g₃ (col3 (Q x) c) i)) (col3 (Q x) c) r / cubicDen g₂ g₃ (Q x))
  simp only [div_eq_mul_inv]
  exact hcr.mul hinv

theorem cd_coord {n : ℕ} (ij : Fin (8 + 1) × Fin (8 + 1)) :
    ContDiff ℝ n (fun P : HSpace 8 => P ij) := by
  first
  | exact contDiff_apply ℝ ℂ ij
  | exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (8 + 1) × Fin (8 + 1) => ℂ) ij).contDiff
  | fun_prop

/-! ### The partial traces, the two 1-forms and ω₀ -/

variable (e : Fin 3 × Fin 3 ≃ Fin 9)

/-- Partial trace over the second Segre factor: (tr₂ P)(r, c) = Σ_l P((r,l),(c,l)). -/
def trR (P : HSpace 8) : Fin 3 → Fin 3 → ℂ := fun r c => ∑ l, P (e (r, l), e (c, l))

/-- Partial trace over the first Segre factor: (tr₁ P)(r, c) = Σ_m P((m,r),(m,c)). -/
def trL (P : HSpace 8) : Fin 3 → Fin 3 → ℂ := fun r c => ∑ m, P (e (m, r), e (m, c))

/-- The real-linear (indeed complex-linear) functional V ↦ Σ_t κ_t V(I t, J t) on HSpace 8. -/
noncomputable def oneForm (κ : Fin 3 × Fin 3 × Fin 3 → ℂ) (I J : Fin 3 × Fin 3 × Fin 3 → Fin 9) :
    HSpace 8 →L[ℝ] ℂ :=
  ∑ t, κ t • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (8 + 1) × Fin (8 + 1) => ℂ) (I t, J t)

theorem oneForm_apply (κ : Fin 3 × Fin 3 × Fin 3 → ℂ) (I J : Fin 3 × Fin 3 × Fin 3 → Fin 9)
    (V : HSpace 8) : oneForm κ I J V = ∑ t, κ t * V (I t, J t) := by
  first
  | simp [oneForm]
  | simp only [oneForm, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- First factor: α₁(P)(V) = Σ_{c,l,r} Ω̃₁-coefficient(tr₂ P)(r,c) · V((r,l),(c,l)) = Ω̃₁(tr₂ P)(tr₂ V).
Index t = (c, l, r). -/
noncomputable def alpha1 (g₂ g₃ : ℂ) (P : HSpace 8) : HSpace 8 →L[ℝ] ℂ :=
  oneForm (fun t => cubicCoef g₂ g₃ (trR e P) t.2.2 t.1) (fun t => e (t.2.2, t.2.1))
    (fun t => e (t.1, t.2.1))

/-- Second factor: α₂(P)(V) = Ω̃₂(tr₁ P)(tr₁ V). Index t = (c, m, r). -/
noncomputable def alpha2 (h₂ h₃ : ℂ) (P : HSpace 8) : HSpace 8 →L[ℝ] ℂ :=
  oneForm (fun t => cubicCoef h₂ h₃ (trL e P) t.2.2 t.1) (fun t => e (t.2.1, t.2.2))
    (fun t => e (t.2.1, t.1))

/-- The curried wedge: v ↦ (w ↦ α(v) β(w 0)). -/
noncomputable def wedgeT (α β : HSpace 8 →L[ℝ] ℂ) : HSpace 8 →L[ℝ] (HSpace 8 [⋀^Fin 1]→L[ℝ] ℂ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := HSpace 8) (F := ℂ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp (α.smulRight β)

theorem wedgeT_apply (α β : HSpace 8 →L[ℝ] ℂ) (v : HSpace 8) (w : Fin 1 → HSpace 8) :
    wedgeT α β v w = α v * β (w 0) := by
  first
  | rfl
  | simp [wedgeT, ContinuousAlternatingMap.ofSubsingletonLIE]

/-- **The test form** ω₀ = α₁ ∧ α₂ (no cutoff; global on HSpace 8). Parameters: the Segre index `e`, the
coefficients (g₂, g₃) of the first cubic and (h₂, h₃) of the second. -/
noncomputable def omega0 (g₂ g₃ h₂ h₃ : ℂ) : AmbientForm (HSpace 8) (2 * 1) := fun P =>
  ContinuousAlternatingMap.alternatizeUncurryFin (wedgeT (alpha1 e g₂ g₃ P) (alpha2 e h₂ h₃ P))

theorem hsa0' : ∀ j : Fin 1, (0 : Fin (1 + 1)).succAbove j = 1 := by decide
theorem hsa1' : ∀ j : Fin 1, (1 : Fin (1 + 1)).succAbove j = 0 := by decide

/-- The value of ω₀ on two vectors. -/
theorem omega0_apply (g₂ g₃ h₂ h₃ : ℂ) (P : HSpace 8) (V : Fin (1 + 1) → HSpace 8) :
    omega0 e g₂ g₃ h₂ h₃ P V =
      alpha1 e g₂ g₃ P (V 0) * alpha2 e h₂ h₃ P (V 1) -
        alpha1 e g₂ g₃ P (V 1) * alpha2 e h₂ h₃ P (V 0) := by
  have h2 : ∀ f : Fin (1 + 1) → ℂ, ∑ i : Fin (1 + 1), f i = f 0 + f 1 :=
    fun f => Fin.sum_univ_two f
  have r0 : (0 : Fin (1 + 1)).removeNth V = fun _ : Fin 1 => V 1 :=
    funext fun j => congrArg V (hsa0' j)
  have r1 : (1 : Fin (1 + 1)).removeNth V = fun _ : Fin 1 => V 0 :=
    funext fun j => congrArg V (hsa1' j)
  have v0 : (0 : Fin (1 + 1)).val = 0 := rfl
  have v1 : (1 : Fin (1 + 1)).val = 1 := rfl
  show (ContinuousAlternatingMap.alternatizeUncurryFin
      (wedgeT (alpha1 e g₂ g₃ P) (alpha2 e h₂ h₃ P)) : HSpace 8 [⋀^Fin (1 + 1)]→L[ℝ] ℂ) V = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, h2]
  simp only [r0, r1, v0, v1, pow_zero, pow_one, one_smul, neg_smul, wedgeT_apply]
  first
  | exact (sub_eq_add_neg _ _).symm
  | ring

theorem cd_trR {n : ℕ} (r c : Fin 3) : ContDiff ℝ n (fun P : HSpace 8 => trR e P r c) :=
  ContDiff.sum (fun l _ => cd_coord (e (r, l), e (c, l)))

theorem cd_trL {n : ℕ} (r c : Fin 3) : ContDiff ℝ n (fun P : HSpace 8 => trL e P r c) :=
  ContDiff.sum (fun m _ => cd_coord (e (m, r), e (m, c)))

theorem cd_oneForm {n : ℕ} {κ : HSpace 8 → Fin 3 × Fin 3 × Fin 3 → ℂ}
    (hκ : ∀ t, ContDiff ℝ n (fun P => κ P t)) (I J : Fin 3 × Fin 3 × Fin 3 → Fin 9) :
    ContDiff ℝ n (fun P => oneForm (κ P) I J) := by
  refine contDiff_clm_apply_iff.mpr (fun V => ?_)
  simp only [oneForm_apply]
  exact ContDiff.sum (fun t _ => (hκ t).mul contDiff_const)

theorem cd_alpha1 {n : ℕ} {g₂ g₃ : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) :
    ContDiff ℝ n (fun P => alpha1 e g₂ g₃ P) := by
  unfold alpha1
  exact cd_oneForm (κ := fun P t => cubicCoef g₂ g₃ (trR e P) t.2.2 t.1)
    (fun t => cd_cubicCoef hΔ (Q := fun P => trR e P) (fun r c => cd_trR e r c) t.2.2 t.1) _ _

theorem cd_alpha2 {n : ℕ} {h₂ h₃ : ℂ} (hΔ : h₂ ^ 3 - 27 * h₃ ^ 2 ≠ 0) :
    ContDiff ℝ n (fun P => alpha2 e h₂ h₃ P) := by
  unfold alpha2
  exact cd_oneForm (κ := fun P t => cubicCoef h₂ h₃ (trL e P) t.2.2 t.1)
    (fun t => cd_cubicCoef hΔ (Q := fun P => trL e P) (fun r c => cd_trL e r c) t.2.2 t.1) _ _

theorem cd_wedgeT {n : ℕ} {A B : HSpace 8 → HSpace 8 →L[ℝ] ℂ} (hA : ContDiff ℝ n A)
    (hB : ContDiff ℝ n B) : ContDiff ℝ n (fun P => wedgeT (A P) (B P)) := by
  refine contDiff_clm_apply_iff.mpr (fun v => ?_)
  have hrw : (fun P => wedgeT (A P) (B P) v) = fun P =>
      ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := HSpace 8) (F := ℂ) (0 : Fin 1)
        (A P v • B P) := by
    funext P
    rfl
  rw [hrw]
  refine (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := HSpace 8) (F := ℂ)
    (0 : Fin 1)).contDiff.comp ?_
  refine contDiff_clm_apply_iff.mpr (fun w => ?_)
  have hrw2 : (fun P => (A P v • B P) w) = fun P => A P v * B P w := by
    funext P
    rfl
  rw [hrw2]
  exact (hA.clm_apply contDiff_const).mul (hB.clm_apply contDiff_const)

/-- **Stage 1.** ω₀ is C^∞ on all of HSpace 8, for any Segre index `e` and any two NONSINGULAR Weierstrass
cubics (the only hypotheses: g₂³ − 27g₃² ≠ 0 and h₂³ − 27h₃² ≠ 0). -/
theorem omega0_contDiff {g₂ g₃ h₂ h₃ : ℂ} (hΔ₁ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hΔ₂ : h₂ ^ 3 - 27 * h₃ ^ 2 ≠ 0) : ∀ r : ℕ, ContDiff ℝ r (omega0 e g₂ g₃ h₂ h₃) := by
  intro r
  have hT : ContDiff ℝ r (fun P => wedgeT (alpha1 e g₂ g₃ P) (alpha2 e h₂ h₃ P)) :=
    cd_wedgeT (cd_alpha1 e hΔ₁) (cd_alpha2 e hΔ₂)
  first
  | exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HSpace 8) ℂ).contDiff.comp hT
  | (convert (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HSpace 8) ℂ).contDiff.comp hT using 1)

end Omega0


/-! ## hodge-omega0, stage 2: the rotation (type) clause of `OffDiagonalTest` for ω₀, type (a, b) = (2, 0)

Paper (OMEGA0-NOTES.md §2). Let g be a holomorphic lift, w = g u, G = dg_u (ℂ-linear), D = d(projPt ∘ g)_u.
For a functional ℓ(V) = Σ_t κ_t V(I t, J t) on HSpace n,
  ℓ(projPt (g y)) = N(y) / S(y),  N(y) = Σ_t κ_t g_{I t}(y) conj(g_{J t}(y)),  S(y) = Σ_j |g_j(y)|².
If w is in the "left kernel": Σ_t κ_t w_{I t} conj(ξ_{J t}) = 0 for every ξ (`hker`), then N(u) = 0 and the
conj(G v) part of dN dies, so ℓ(D v) = S(u)⁻¹ Σ_t κ_t conj(w_{J t}) (G v)_{I t}, which is ℂ-linear in v
(`rot_lemma`). For ω₀'s two factors the kernel condition holds at every RANK-ONE w = x ⊗ y, by the identity
(a × (μx)) · x = 0 (`cross3_dot`) applied to the columns (tr₂ projPt w)_c = μ_c x (`kernel1`, `kernel2`).
No Δ ≠ 0, no uniformisation, no several-variable regularity is used: only real differentiability AT u. -/

noncomputable section Rotation

theorem normSum_ne_zero'' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  simpa only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, ne_eq,
    Complex.ofReal_eq_zero] using hp.ne'

/-- `projPt ∘ g` is real differentiable at u when g is complex differentiable at u and g u ≠ 0
(the argument of tangency.lean's `holLift_differentiableAt`, at one point). -/
theorem projPt_comp_differentiableAt {n d : ℕ} {g : HChartSpace d → (Fin (n + 1) → ℂ)}
    {u : HChartSpace d} (hgC : DifferentiableAt ℂ g u) (hw : g u ≠ 0) :
    DifferentiableAt ℝ (fun t => projPt (g t)) u := by
  have hgR : DifferentiableAt ℝ g u := hgC.restrictScalars ℝ
  have hcoord : ∀ i, DifferentiableAt ℝ (fun t => g t i) u := fun i => differentiableAt_pi.1 hgR i
  have hstar : ∀ i, DifferentiableAt ℝ (fun t => star (g t i)) u := fun i => (hcoord i).star
  refine differentiableAt_pi.2 (fun ij => ?_)
  have hnum : DifferentiableAt ℝ (fun t => g t ij.1 * star (g t ij.2)) u :=
    (hcoord ij.1).mul (hstar ij.2)
  have hden : DifferentiableAt ℝ (fun t => ∑ k, g t k * star (g t k)) u :=
    DifferentiableAt.fun_sum (fun k _ => (hcoord k).mul (hstar k))
  have hne : (fun t => ∑ k, g t k * star (g t k)) u ≠ 0 := normSum_ne_zero'' hw
  have hfun : (fun t => projPt (g t) ij) =
      (fun t => g t ij.1 * star (g t ij.2)) * (fun t => ∑ k, g t k * star (g t k))⁻¹ := by
    funext t
    show g t ij.1 * star (g t ij.2) / (∑ k, g t k * star (g t k)) =
      (g t ij.1 * star (g t ij.2)) * (∑ k, g t k * star (g t k))⁻¹
    exact div_eq_mul_inv _ _
  have hprod := hnum.mul (hden.inv hne)
  rw [← hfun] at hprod
  exact hprod

/-- The functional V ↦ Σ_t κ_t V(I t, J t) on HSpace n. -/
def linForm {n : ℕ} {T : Type*} [Fintype T] (κ : T → ℂ) (I J : T → Fin (n + 1)) :
    HSpace n →L[ℝ] ℂ :=
  ∑ t, κ t • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) × Fin (n + 1) => ℂ) (I t, J t)

theorem linForm_apply {n : ℕ} {T : Type*} [Fintype T] (κ : T → ℂ) (I J : T → Fin (n + 1))
    (V : HSpace n) : linForm κ I J V = ∑ t, κ t * V (I t, J t) := by
  first
  | simp [linForm]
  | simp only [linForm, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- **Abstract rotation lemma.** If the base point w = g u is in the left kernel of the coefficient pattern
(κ, I, J), then V ↦ Σ_t κ_t V(I t, J t) composed with D = d(projPt ∘ g)_u is ℂ-linear. -/
theorem rot_lemma {n d : ℕ} {T : Type*} [Fintype T] (κ : T → ℂ) (I J : T → Fin (n + 1))
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {u : HChartSpace d}
    (hg : DifferentiableAt ℂ g u) (hw : g u ≠ 0)
    (hker : ∀ ξ : Fin (n + 1) → ℂ, ∑ t, κ t * (g u (I t) * star (ξ (J t))) = 0)
    (z : ℂ) (v : HChartSpace d) :
    ∑ t, κ t * fderiv ℝ (fun y => projPt (g y)) u (z • v) (I t, J t) =
      z * ∑ t, κ t * fderiv ℝ (fun y => projPt (g y)) u v (I t, J t) := by
  classical
  have hf : HasFDerivAt (fun y => projPt (g y)) (fderiv ℝ (fun y => projPt (g y)) u) u :=
    (projPt_comp_differentiableAt hg hw).hasFDerivAt
  have hℓf : HasFDerivAt (fun y => linForm κ I J (projPt (g y)))
      ((linForm κ I J).comp (fderiv ℝ (fun y => projPt (g y)) u)) u :=
    (linForm κ I J).hasFDerivAt.comp u hf
  have hgR : HasFDerivAt g ((fderiv ℂ g u).restrictScalars ℝ) u :=
    hg.hasFDerivAt.restrictScalars ℝ
  have hc : ∀ i, HasFDerivAt (fun y => g y i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ) i).comp
        ((fderiv ℂ g u).restrictScalars ℝ)) u :=
    fun i => hasFDerivAt_pi'.1 hgR i
  have hN := HasFDerivAt.fun_sum (u := Finset.univ) (fun t (_ : t ∈ Finset.univ) =>
    ((hc (I t)).fun_mul (hc (J t)).star).const_mul (κ t))
  have hS := HasFDerivAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
    (hc j).fun_mul (hc j).star)
  have hSne : (∑ j, g u j * star (g u j)) ≠ 0 := normSum_ne_zero'' hw
  have hSinv := (hS.differentiableAt.inv hSne).hasFDerivAt
  have hH := hN.mul hSinv
  have hfun : (fun y => linForm κ I J (projPt (g y))) =
      (fun y => ∑ t, κ t * (g y (I t) * star (g y (J t)))) *
        (fun y => ∑ j, g y j * star (g y j))⁻¹ := by
    funext y
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [linForm_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    first
    | (show κ t * (g y (I t) * star (g y (J t)) / ∑ j, g y j * star (g y j)) =
          κ t * (g y (I t) * star (g y (J t))) * (∑ j, g y j * star (g y j))⁻¹; ring)
    | (simp only [projPt]; ring)
  rw [hfun] at hℓf
  have hEq := hℓf.unique hH
  have key : ∀ x : HChartSpace d, linForm κ I J (fderiv ℝ (fun y => projPt (g y)) u x) =
      (∑ j, g u j * star (g u j))⁻¹ *
        ∑ t, κ t * (star (g u (J t)) * fderiv ℂ g u x (I t)) := by
    intro x
    have e1 : linForm κ I J (fderiv ℝ (fun y => projPt (g y)) u x) =
        ((linForm κ I J).comp (fderiv ℝ (fun y => projPt (g y)) u)) x := rfl
    have h0 := hker (g u)
    have hk := hker (fderiv ℂ g u x)
    rw [e1, hEq]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Pi.inv_apply, h0, zero_mul, zero_add, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe, starL'_apply,
      mul_add, Finset.sum_add_distrib, hk, mul_zero]
  have hGz : fderiv ℂ g u (z • v) = z • fderiv ℂ g u v := map_smul _ z v
  rw [← linForm_apply κ I J (fderiv ℝ (fun y => projPt (g y)) u (z • v)),
    ← linForm_apply κ I J (fderiv ℝ (fun y => projPt (g y)) u v), key, key, hGz]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  ring

/-! ### The kernel condition for the two factors of ω₀ at a rank-one point -/

variable (e : Fin 3 × Fin 3 ≃ Fin 9)

/-- The Segre product x ⊗ y in the homogeneous coordinates of P⁸, indexed through `e`
(the `tens` of NEXT-CASE.md / segre-*.lean, specialised to p = q = 2). -/
def tens3 (x y : Fin 3 → ℂ) : Fin 9 → ℂ := fun c => x (e.symm c).1 * y (e.symm c).2

theorem tens3_apply (x y : Fin 3 → ℂ) (m l : Fin 3) : tens3 e x y (e (m, l)) = x m * y l := by
  show x (e.symm (e (m, l))).1 * y (e.symm (e (m, l))).2 = x m * y l
  rw [Equiv.symm_apply_apply]

/-- (a × (μx)) · x = 0 for the bilinear cross product. -/
theorem cross3_dot (a q x : Fin 3 → ℂ) (μ : ℂ) (hq : ∀ r, q r = x r * μ) :
    ∑ r, cross3 a q r * x r = 0 := by
  have c0 : cross3 a q 0 = a 1 * q 2 - a 2 * q 1 := rfl
  have c1 : cross3 a q 1 = a 2 * q 0 - a 0 * q 2 := rfl
  have c2 : cross3 a q 2 = a 0 * q 1 - a 1 * q 0 := rfl
  rw [Fin.sum_univ_three, c0, c1, c2, hq 0, hq 1, hq 2]
  ring

/-- If column c of Q is a multiple of x, the c-th coefficient row of Ω̃(Q) annihilates x. -/
theorem coef_kernel {g₂ g₃ : ℂ} {Q : Fin 3 → Fin 3 → ℂ} {c : Fin 3} {x : Fin 3 → ℂ} {μ : ℂ}
    (hq : ∀ r, col3 Q c r = x r * μ) : ∑ r, cubicCoef g₂ g₃ Q r c * x r = 0 := by
  have h := cross3_dot (fun i => star (gF g₂ g₃ (col3 Q c) i)) (col3 Q c) x μ hq
  calc ∑ r, cubicCoef g₂ g₃ Q r c * x r
      = (∑ r, cross3 (fun i => star (gF g₂ g₃ (col3 Q c) i)) (col3 Q c) r * x r) /
          cubicDen g₂ g₃ Q := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        unfold cubicCoef
        ring
    _ = 0 := by rw [h, zero_div]

theorem col_trR_tens (x y : Fin 3 → ℂ) (c r : Fin 3) :
    col3 (trR e (projPt (tens3 e x y))) c r =
      x r * (∑ l, y l * star (x c * y l) / (∑ j, tens3 e x y j * star (tens3 e x y j))) := by
  show (∑ l, projPt (tens3 e x y) (e (r, l), e (c, l))) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  show tens3 e x y (e (r, l)) * star (tens3 e x y (e (c, l))) /
      (∑ j, tens3 e x y j * star (tens3 e x y j)) = _
  rw [tens3_apply, tens3_apply]
  ring

theorem col_trL_tens (x y : Fin 3 → ℂ) (c r : Fin 3) :
    col3 (trL e (projPt (tens3 e x y))) c r =
      y r * (∑ m, x m * star (x m * y c) / (∑ j, tens3 e x y j * star (tens3 e x y j))) := by
  show (∑ m, projPt (tens3 e x y) (e (m, r), e (m, c))) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  show tens3 e x y (e (m, r)) * star (tens3 e x y (e (m, c))) /
      (∑ j, tens3 e x y j * star (tens3 e x y j)) = _
  rw [tens3_apply, tens3_apply]
  ring

/-- Kernel condition for the first factor α₁ at the rank-one point x ⊗ y. -/
theorem kernel1 (g₂ g₃ : ℂ) (x y : Fin 3 → ℂ) (ξ : Fin 9 → ℂ) :
    ∑ t : Fin 3 × Fin 3 × Fin 3,
      cubicCoef g₂ g₃ (trR e (projPt (tens3 e x y))) t.2.2 t.1 *
        (tens3 e x y (e (t.2.2, t.2.1)) * star (ξ (e (t.1, t.2.1)))) = 0 := by
  have hsum : ∀ c, ∑ r, cubicCoef g₂ g₃ (trR e (projPt (tens3 e x y))) r c * x r = 0 :=
    fun c => coef_kernel (col_trR_tens e x y c)
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun l _ => ?_))
  calc ∑ r, cubicCoef g₂ g₃ (trR e (projPt (tens3 e x y))) r c *
        (tens3 e x y (e (r, l)) * star (ξ (e (c, l))))
      = (∑ r, cubicCoef g₂ g₃ (trR e (projPt (tens3 e x y))) r c * x r) *
          (y l * star (ξ (e (c, l)))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [tens3_apply]
        ring
    _ = 0 := by rw [hsum c, zero_mul]

/-- Kernel condition for the second factor α₂ at the rank-one point x ⊗ y. -/
theorem kernel2 (h₂ h₃ : ℂ) (x y : Fin 3 → ℂ) (ξ : Fin 9 → ℂ) :
    ∑ t : Fin 3 × Fin 3 × Fin 3,
      cubicCoef h₂ h₃ (trL e (projPt (tens3 e x y))) t.2.2 t.1 *
        (tens3 e x y (e (t.2.1, t.2.2)) * star (ξ (e (t.2.1, t.1)))) = 0 := by
  have hsum : ∀ c, ∑ r, cubicCoef h₂ h₃ (trL e (projPt (tens3 e x y))) r c * y r = 0 :=
    fun c => coef_kernel (col_trL_tens e x y c)
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun m _ => ?_))
  calc ∑ r, cubicCoef h₂ h₃ (trL e (projPt (tens3 e x y))) r c *
        (tens3 e x y (e (m, r)) * star (ξ (e (m, c))))
      = (∑ r, cubicCoef h₂ h₃ (trL e (projPt (tens3 e x y))) r c * y r) *
          (x m * star (ξ (e (m, c)))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [tens3_apply]
        ring
    _ = 0 := by rw [hsum c, zero_mul]

/-- **Stage 2 (rotation clause), abstract X.** Hypothesis on X (the only one): every nonzero homogeneous
vector over a point of X is a rank-one tensor x ⊗ y. Then for every holomorphic lift g into X, every u in its
domain, every z (unit or not) and all tangent vectors, ω₀ picks up exactly z² = z² · conj(z)⁰.
No Δ ≠ 0, no fact about elliptic curves. -/
theorem omega0_rotation (g₂ g₃ h₂ h₃ : ℂ) {d : ℕ} {X : Set (HSpace 8)}
    (hX : ∀ w : Fin 9 → ℂ, w ≠ 0 → projPt w ∈ X → ∃ x y : Fin 3 → ℂ, w = tens3 e x y)
    (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (8 + 1) → ℂ)) (hg : HolLiftInto X U g)
    (u : HChartSpace d) (hu : u ∈ U) (z : ℂ) (v : Fin (2 * 1) → HChartSpace d) :
    omega0 e g₂ g₃ h₂ h₃ (projPt (g u))
        (fun j => fderiv ℝ (fun t => projPt (g t)) u (z • v j)) =
      (z ^ 2 * (star z) ^ 0) *
        omega0 e g₂ g₃ h₂ h₃ (projPt (g u)) (fun j => fderiv ℝ (fun t => projPt (g t)) u (v j)) := by
  obtain ⟨hU, hgd, hnz⟩ := hg
  have hgC : DifferentiableAt ℂ g u := (hgd u hu).differentiableAt (hU.mem_nhds hu)
  obtain ⟨hw, hwX⟩ := hnz u hu
  obtain ⟨x, y, hxy⟩ := hX (g u) hw hwX
  have hk1 : ∀ ξ : Fin (8 + 1) → ℂ, ∑ t : Fin 3 × Fin 3 × Fin 3,
      cubicCoef g₂ g₃ (trR e (projPt (g u))) t.2.2 t.1 *
        (g u (e (t.2.2, t.2.1)) * star (ξ (e (t.1, t.2.1)))) = 0 := by
    intro ξ
    rw [hxy]
    exact kernel1 e g₂ g₃ x y ξ
  have hk2 : ∀ ξ : Fin (8 + 1) → ℂ, ∑ t : Fin 3 × Fin 3 × Fin 3,
      cubicCoef h₂ h₃ (trL e (projPt (g u))) t.2.2 t.1 *
        (g u (e (t.2.1, t.2.2)) * star (ξ (e (t.2.1, t.1)))) = 0 := by
    intro ξ
    rw [hxy]
    exact kernel2 e h₂ h₃ x y ξ
  have k1 : ∀ w' : HChartSpace d,
      alpha1 e g₂ g₃ (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u (z • w')) =
        z * alpha1 e g₂ g₃ (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u w') := by
    intro w'
    unfold alpha1
    rw [oneForm_apply, oneForm_apply]
    exact rot_lemma (fun t : Fin 3 × Fin 3 × Fin 3 => cubicCoef g₂ g₃ (trR e (projPt (g u))) t.2.2 t.1)
      (fun t => e (t.2.2, t.2.1)) (fun t => e (t.1, t.2.1)) hgC hw hk1 z w'
  have k2 : ∀ w' : HChartSpace d,
      alpha2 e h₂ h₃ (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u (z • w')) =
        z * alpha2 e h₂ h₃ (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u w') := by
    intro w'
    unfold alpha2
    rw [oneForm_apply, oneForm_apply]
    exact rot_lemma (fun t : Fin 3 × Fin 3 × Fin 3 => cubicCoef h₂ h₃ (trL e (projPt (g u))) t.2.2 t.1)
      (fun t => e (t.2.1, t.2.2)) (fun t => e (t.2.1, t.1)) hgC hw hk2 z w'
  rw [omega0_apply, omega0_apply]
  simp only [k1, k2]
  ring

/-- The rank-one hypothesis of `omega0_rotation` holds for the concrete X = E₁ × E₂ (Segre image of the two
cubics), for any coefficients: a nonzero w with projPt w = projPt (x ⊗ y) is a multiple of x ⊗ y. -/
theorem eq_smul_of_projPt_eq {n : ℕ} {w w' : Fin (n + 1) → ℂ} (hw : w ≠ 0) (hw' : w' ≠ 0)
    (h : projPt w = projPt w') : ∃ c : ℂ, w = c • w' := by
  obtain ⟨j₀, hj₀⟩ : ∃ j, w' j ≠ 0 := by
    by_contra! hc
    exact hw' (funext hc)
  have hS := normSum_ne_zero'' hw
  have hS' := normSum_ne_zero'' hw'
  have hii : ∀ i, w i * star (w j₀) / (∑ j, w j * star (w j)) =
      w' i * star (w' j₀) / (∑ j, w' j * star (w' j)) := fun i => congrFun h (i, j₀)
  have hwj : w j₀ ≠ 0 := by
    intro h0
    have h1 := hii j₀
    rw [h0, zero_mul, zero_div] at h1
    have h2 : w' j₀ * star (w' j₀) = 0 := by
      have := h1.symm
      rwa [div_eq_zero_iff, or_iff_left hS'] at this
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hj₀ h3
    · exact hj₀ (star_eq_zero.mp h3)
  have hswj : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
  refine ⟨star (w' j₀) * (∑ j, w j * star (w j)) /
    ((∑ j, w' j * star (w' j)) * star (w j₀)), funext fun i => ?_⟩
  have hi := hii i
  rw [Pi.smul_apply, smul_eq_mul]
  first
  | (rw [div_eq_div_iff hS hS'] at hi
     rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hS' hswj)]
     linear_combination hi)
  | (field_simp at hi ⊢
     linear_combination hi)

theorem tens3_ne_zero {x y : Fin 3 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : tens3 e x y ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, x m ≠ 0 := by
    by_contra! hc
    exact hx (funext hc)
  obtain ⟨l, hl⟩ : ∃ l, y l ≠ 0 := by
    by_contra! hc
    exact hy (funext hc)
  intro h
  have := congrFun h (e (m, l))
  rw [tens3_apply] at this
  exact mul_ne_zero hm hl this

/-- The concrete X = E₁ × E₂ ⊂ P⁸ for the cubics with coefficients (g₂, g₃) and (h₂, h₃). -/
def ellProd (g₂ g₃ h₂ h₃ : ℂ) : Set (HSpace 8) :=
  {P | ∃ x y : Fin 3 → ℂ, x ≠ 0 ∧ y ≠ 0 ∧ cubicF g₂ g₃ x = 0 ∧ cubicF h₂ h₃ y = 0 ∧
    projPt (tens3 e x y) = P}

theorem ellProd_rankOne (g₂ g₃ h₂ h₃ : ℂ) :
    ∀ w : Fin 9 → ℂ, w ≠ 0 → projPt w ∈ ellProd e g₂ g₃ h₂ h₃ → ∃ x y : Fin 3 → ℂ, w = tens3 e x y := by
  intro w hw hwX
  obtain ⟨x, y, hx, hy, -, -, hP⟩ := hwX
  obtain ⟨c, hc⟩ := eq_smul_of_projPt_eq hw (tens3_ne_zero e hx hy) hP.symm
  refine ⟨c • x, y, ?_⟩
  rw [hc]
  funext k
  show c * (x (e.symm k).1 * y (e.symm k).2) = (c * x (e.symm k).1) * y (e.symm k).2
  ring

/-- **Stage 2, assembled.** For the concrete X = E₁ × E₂ and nonsingular cubics, `OffDiagonalTest X 2 1 ω₀`
holds GIVEN its closedness clause `hcl` (stated verbatim as in the definition). Smoothness is stage 1 and the
rotation clause is `omega0_rotation`; both are proved. Stage 3 replaces `hcl` by facts about a
uniformisation. -/
theorem omega0_offDiagonal_of_closed {g₂ g₃ h₂ h₃ : ℂ} (hΔ₁ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hΔ₂ : h₂ ^ 3 - 27 * h₃ ^ 2 ≠ 0)
    (hcl : ∀ (U : Set (HChartSpace 2)) (g : HChartSpace 2 → (Fin (8 + 1) → ℂ)),
      HolLiftInto (ellProd e g₂ g₃ h₂ h₃) U g → ∀ u ∈ U, ∀ v : Fin (2 * 1 + 1) → HChartSpace 2,
        extDeriv (omega0 e g₂ g₃ h₂ h₃) (projPt (g u))
          (fun j => fderiv ℝ (fun t => projPt (g t)) u (v j)) = 0) :
    OffDiagonalTest (ellProd e g₂ g₃ h₂ h₃) 2 1 (omega0 e g₂ g₃ h₂ h₃) := by
  refine ⟨omega0_contDiff e hΔ₁ hΔ₂, 2, 0, rfl, by norm_num, ?_⟩
  intro U g hg u hu
  exact ⟨hcl U g hg u hu, fun z _ v =>
    omega0_rotation e g₂ g₃ h₂ h₃ (ellProd_rankOne e g₂ g₃ h₂ h₃) U g hg u hu z v⟩

end Rotation


/-! ## hodge-omega0, stage 3: the closedness clause from explicit hypotheses on a uniformisation

Paper (OMEGA0-NOTES.md §3). If a C^∞ map Φ : ℂ² → HSpace 8 pulls ω back to a CONSTANT form, then by Mathlib's
`extDeriv_pullback`, dω vanishes on all vectors in the range of dΦ at every point of Φ(ℂ²). If moreover every
holomorphic lift into X has its pushed-forward tangent vectors inside the range of dΦ at some preimage point,
the closedness clause of `OffDiagonalTest` follows. The facts about the elliptic curves that this needs are
NOT proved here; they are the explicit hypotheses `hΦ`, `hpull`, `hcover` below. -/

noncomputable section Closed

/-- Generic: a form whose pullback along a C² map is constant has dω = 0 on the image of dΦ. -/
theorem extDeriv_eq_zero_of_const_pullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} (ω : F → F [⋀^Fin m]→L[ℝ] ℂ) (Φ : E → F)
    (hω : ∀ r : ℕ, ContDiff ℝ r ω) (hΦ : ∀ r : ℕ, ContDiff ℝ r Φ) (c : E [⋀^Fin m]→L[ℝ] ℂ)
    (hpull : ∀ w, (ω (Φ w)).compContinuousLinearMap (fderiv ℝ Φ w) = c)
    (w : E) (a : Fin (m + 1) → E) :
    extDeriv ω (Φ w) (fun j => fderiv ℝ Φ w (a j)) = 0 := by
  have hω1 : ContDiff ℝ 1 ω := by first | exact_mod_cast hω 1 | simpa using hω 1
  have hΦ2 : ContDiff ℝ 2 Φ := by first | exact_mod_cast hΦ 2 | simpa using hΦ 2
  have hωd : DifferentiableAt ℝ ω (Φ w) := hω1.differentiable one_ne_zero (Φ w)
  have hpb : extDeriv (fun x => (ω (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x)) w =
      (extDeriv ω (Φ w)).compContinuousLinearMap (fderiv ℝ Φ w) :=
    extDeriv_pullback hωd hΦ2.contDiffAt (le_of_eq minSmoothness_of_isRCLikeNormedField)
  have hconst : (fun x => (ω (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x)) = fun _ => c :=
    funext hpull
  rw [hconst] at hpb
  have h0 : extDeriv (fun _ : E => c) w = 0 := by
    first
    | (show ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (fun _ : E => c) w) = 0
       rw [fderiv_const_apply]
       exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ))
    | simp [extDeriv]
  rw [h0] at hpb
  have h1 : extDeriv ω (Φ w) (fun j => fderiv ℝ Φ w (a j)) =
      ((extDeriv ω (Φ w)).compContinuousLinearMap (fderiv ℝ Φ w)) a := by
    first
    | rfl
    | (rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]; rfl)
  rw [h1, ← hpb]
  first
  | rfl
  | simp

/-- The hypothesis "Φ*ω₀ = ¼ dz₁ ∧ dz₂" makes the pullback constant. -/
theorem omega0_pullback_const (e : Fin 3 × Fin 3 ≃ Fin 9) (g₂ g₃ h₂ h₃ : ℂ)
    (Φ : HChartSpace 2 → HSpace 8)
    (hpull : ∀ (w : HChartSpace 2) (V : Fin (2 * 1) → HChartSpace 2),
      omega0 e g₂ g₃ h₂ h₃ (Φ w) (fun j => fderiv ℝ Φ w (V j)) =
        (1 / 4 : ℂ) * (V 0 0 * V 1 1 - V 0 1 * V 1 0)) (w : HChartSpace 2) :
    (omega0 e g₂ g₃ h₂ h₃ (Φ w)).compContinuousLinearMap (fderiv ℝ Φ w) =
      (omega0 e g₂ g₃ h₂ h₃ (Φ 0)).compContinuousLinearMap (fderiv ℝ Φ 0) := by
  ext V
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact (hpull w V).trans (hpull 0 V).symm

/-- **Stage 3 (closedness clause), from explicit hypotheses.** For ANY X, any Φ : ℂ² → HSpace 8 such that
 (hΦ)     Φ is C^∞ (real sense),
 (hpull)  Φ*ω₀ = ¼ dz₁ ∧ dz₂ on all of ℂ²,
 (hcover) for every holomorphic lift g into X and u in its domain there is w with Φ w = projPt (g u) and every
          vector d(projPt ∘ g)_u v lies in the range of dΦ_w,
the closedness clause of `OffDiagonalTest X 2 1 ω₀` holds. Nothing about Φ beyond these is used. -/
theorem omega0_closed_of_param (e : Fin 3 × Fin 3 ≃ Fin 9) {g₂ g₃ h₂ h₃ : ℂ}
    (hΔ₁ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) (hΔ₂ : h₂ ^ 3 - 27 * h₃ ^ 2 ≠ 0) {X : Set (HSpace 8)}
    (Φ : HChartSpace 2 → HSpace 8) (hΦ : ∀ r : ℕ, ContDiff ℝ r Φ)
    (hpull : ∀ (w : HChartSpace 2) (V : Fin (2 * 1) → HChartSpace 2),
      omega0 e g₂ g₃ h₂ h₃ (Φ w) (fun j => fderiv ℝ Φ w (V j)) =
        (1 / 4 : ℂ) * (V 0 0 * V 1 1 - V 0 1 * V 1 0))
    (hcover : ∀ (U : Set (HChartSpace 2)) (g : HChartSpace 2 → (Fin (8 + 1) → ℂ)),
      HolLiftInto X U g → ∀ u ∈ U, ∃ w : HChartSpace 2, Φ w = projPt (g u) ∧
        ∀ v : HChartSpace 2, ∃ a : HChartSpace 2,
          fderiv ℝ (fun t => projPt (g t)) u v = fderiv ℝ Φ w a) :
    ∀ (U : Set (HChartSpace 2)) (g : HChartSpace 2 → (Fin (8 + 1) → ℂ)),
      HolLiftInto X U g → ∀ u ∈ U, ∀ v : Fin (2 * 1 + 1) → HChartSpace 2,
        extDeriv (omega0 e g₂ g₃ h₂ h₃) (projPt (g u))
          (fun j => fderiv ℝ (fun t => projPt (g t)) u (v j)) = 0 := by
  intro U g hg u hu v
  obtain ⟨w, hw, hcov⟩ := hcover U g hg u hu
  choose a ha using hcov
  have hv : (fun j => fderiv ℝ (fun t => projPt (g t)) u (v j)) =
      fun j => fderiv ℝ Φ w (a (v j)) := funext fun j => ha (v j)
  rw [hv, ← hw]
  exact extDeriv_eq_zero_of_const_pullback (omega0 e g₂ g₃ h₂ h₃) Φ (omega0_contDiff e hΔ₁ hΔ₂) hΦ
    _ (omega0_pullback_const e g₂ g₃ h₂ h₃ Φ hpull) w (fun j => a (v j))

/-- **Stages 1-3 assembled.** `OffDiagonalTest (E₁ × E₂) 2 1 ω₀`, with type (2, 0), for nonsingular cubics,
from the three explicit uniformisation hypotheses of `omega0_closed_of_param`. -/
theorem omega0_offDiagonalTest (e : Fin 3 × Fin 3 ≃ Fin 9) {g₂ g₃ h₂ h₃ : ℂ}
    (hΔ₁ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) (hΔ₂ : h₂ ^ 3 - 27 * h₃ ^ 2 ≠ 0)
    (Φ : HChartSpace 2 → HSpace 8) (hΦ : ∀ r : ℕ, ContDiff ℝ r Φ)
    (hpull : ∀ (w : HChartSpace 2) (V : Fin (2 * 1) → HChartSpace 2),
      omega0 e g₂ g₃ h₂ h₃ (Φ w) (fun j => fderiv ℝ Φ w (V j)) =
        (1 / 4 : ℂ) * (V 0 0 * V 1 1 - V 0 1 * V 1 0))
    (hcover : ∀ (U : Set (HChartSpace 2)) (g : HChartSpace 2 → (Fin (8 + 1) → ℂ)),
      HolLiftInto (ellProd e g₂ g₃ h₂ h₃) U g → ∀ u ∈ U, ∃ w : HChartSpace 2, Φ w = projPt (g u) ∧
        ∀ v : HChartSpace 2, ∃ a : HChartSpace 2,
          fderiv ℝ (fun t => projPt (g t)) u v = fderiv ℝ Φ w a) :
    OffDiagonalTest (ellProd e g₂ g₃ h₂ h₃) 2 1 (omega0 e g₂ g₃ h₂ h₃) :=
  omega0_offDiagonal_of_closed e hΔ₁ hΔ₂ (omega0_closed_of_param e hΔ₁ hΔ₂ Φ hΦ hpull hcover)

end Closed

end OMA.S_wp_hodge_conjecture

#print axioms OMA.S_wp_hodge_conjecture.omega0_contDiff
#print axioms OMA.S_wp_hodge_conjecture.omega0_rotation
#print axioms OMA.S_wp_hodge_conjecture.extDeriv_eq_zero_of_const_pullback
#print axioms OMA.S_wp_hodge_conjecture.omega0_closed_of_param
#print axioms OMA.S_wp_hodge_conjecture.omega0_offDiagonalTest
