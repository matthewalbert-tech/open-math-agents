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

end OMA.S_wp_hodge_conjecture

#print axioms OMA.S_wp_hodge_conjecture.tangency
#print axioms OMA.S_wp_hodge_conjecture.tangency_chart
#print axioms OMA.S_wp_hodge_conjecture.period_extDeriv_offDiagonal_eq_zero
#print axioms OMA.S_wp_hodge_conjecture.period_extDeriv_eq_zero_of_closedOn
#print axioms OMA.S_wp_hodge_conjecture.period_offDiagonal_top_eq_zero
