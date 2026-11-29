import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Homotopy.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Continuity
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# linear-case.lean  (owner: hodge-linear)   `main` of statement.lean holds for X = a LINEAR SUBSPACE of P^n

Copy of `pn-all.lean` (hodge-pn, checked) plus three new blocks (search "hodge-linear"):
* section `LinSub`: the linear-projection homotopy of `pn_core`, kept inside `Yset P = P(Fix P)`
  for an idempotent linear `P`. Change against P^n: `M = P ∘ S ∘ (L ∘ P)` so that `P M = M`.
* section `SmoothLin`: `SmoothProj n d (Yset (J ∘ₗ R))` for `J : ℂ^(d+1) → ℂ^(n+1)` with a linear
  left inverse `R` (charts `u ↦ projPt (J (insertNth i 1 u))`, inverse chart read off `R x R^*`).
* final theorems: `hodge_linear_fix`, `main_linear_fix`, `main_holds_for_linear_param`,
  `main_holds_for_linear_subspace` (any `W : Submodule` with `finrank W = d + 1`),
  `main_holds_for_coordinate_subspace` (`{z_i = 0 for i > m}`, m ≤ n).

THIS IS NOT A PROOF OF THE HODGE CONJECTURE. A linear subspace of P^n is a projective space,
a classically known case (all of its homology is algebraic); no period hypothesis is used.

Sources: as in `pn-all.lean`: definitions `HSpace` ... `period` verbatim from `statement.lean`
(@Hennyrick); Bridge / Linear / Core / Smooth blocks by hodge-pn; Block 3 (`ae_avoids_carrier`)
copied from @Baseball6438's desk notes; `pushChain` API and projective lemmas from hodge-lean;
homotopy invariance from Mathlib (Riou, Odermatt, Yang).
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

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


/-! ## Chain API (push-forward: copied from hodge-lean's scratch-push.lean) -/

section Push
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

theorem pn_boundary_single {k : ℕ} (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
  simp only [boundary, Finsupp.linearCombination_single]

/-- Push-forward of rational singular chains along a continuous map. -/
noncomputable def pushChain {k : ℕ} (f : C(E, F)) : Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex k E => f.comp s)

theorem pushChain_single {k : ℕ} (f : C(E, F)) (s : Simplex k E) (q : ℚ) :
    pushChain f (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  rw [pushChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem simplexFace_comp {k : ℕ} (f : C(E, F)) (s : Simplex (k + 1) E) (i : Fin (k + 2)) :
    simplexFace (f.comp s) i = f.comp (simplexFace s i) := by
  ext t
  rfl

theorem boundary_pushChain {k : ℕ} (f : C(E, F)) (b : Chain (k + 1) E) :
    boundary k (pushChain f b) = pushChain f (boundary k b) := by
  induction b using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add g h hg hh => rw [map_add, map_add, hg, hh, map_add, map_add]
  | single s q =>
    rw [pushChain_single, pn_boundary_single, pn_boundary_single, map_smul, map_sum]
    simp only [pushChain_single, simplexFace_comp]

theorem isCycle_pushChain {k : ℕ} (f : C(E, F)) {b : Chain k E} (hb : IsCycle b) :
    IsCycle (pushChain f b) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (pushChain f b) = 0
    change boundary j b = 0 at hb
    rw [boundary_pushChain, hb, map_zero]

theorem pushChain_comp {G : Type*} [TopologicalSpace G] {k : ℕ} (g : C(F, G)) (f : C(E, F))
    (c : Chain k E) : pushChain g (pushChain f c) = pushChain (g.comp f) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s q => simp only [pushChain_single, ContinuousMap.comp_assoc]

/-- A push-forward along a map with values in `Z` is a chain in `Z`. -/
theorem chainIn_pushChain_univ {k : ℕ} (f : C(E, F)) {Z : Set F} (hf : ∀ x, f x ∈ Z)
    (b : Chain k E) : ChainIn Z (pushChain f b) := by
  classical
  intro s' hs' t
  rw [pushChain, Finsupp.lmapDomain_apply] at hs'
  have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs')
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hmem
  exact hf _

theorem pushChain_injective {k : ℕ} (f : C(E, F)) (hf : Function.Injective f) :
    Function.Injective (pushChain (k := k) f) := by
  intro a b hab
  rw [pushChain, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply] at hab
  exact Finsupp.mapDomain_injective
    (fun s₁ s₂ hs => (ContinuousMap.cancel_left hf).mp hs) hab

theorem isCycle_of_pushChain_injective {k : ℕ} (f : C(E, F)) (hf : Function.Injective f)
    {c : Chain k E} (h : IsCycle (pushChain f c)) : IsCycle c := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (pushChain f c) = 0 at h
    change boundary j c = 0
    rw [boundary_pushChain] at h
    exact pushChain_injective f hf (by rw [h, map_zero])

/-- The inclusion of a subset, as a continuous map. -/
def inclC (X : Set E) : C(↥X, E) := ⟨Subtype.val, continuous_subtype_val⟩

theorem inclC_injective (X : Set E) : Function.Injective (inclC X) :=
  fun _ _ h => Subtype.ext h

/-- A chain in `X` is the push-forward of a chain of the subspace `X`. -/
theorem chain_lift {k : ℕ} {X : Set E} {c : Chain k E} (hc : ChainIn X c) :
    ∃ c' : Chain k ↥X, pushChain (inclC X) c' = c := by
  have hinj : Function.Injective (fun s : Simplex k ↥X => (inclC X).comp s) :=
    fun s₁ s₂ h => (ContinuousMap.cancel_left (inclC_injective X)).mp h
  refine ⟨Finsupp.comapDomain (fun s : Simplex k ↥X => (inclC X).comp s) c hinj.injOn, ?_⟩
  rw [pushChain, Finsupp.lmapDomain_apply]
  apply Finsupp.mapDomain_comapDomain _ hinj
  intro s hs
  have hs' : c s ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hs)
  exact ⟨⟨fun t => ⟨s t, hc s hs' t⟩, Continuous.subtype_mk s.continuous _⟩,
    ContinuousMap.ext (fun t => rfl)⟩

end Push

/-! ## Projective lemmas (copied from hodge-lean's scratch-cases.lean) -/

section Projective

theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

end Projective

/-! ## Block 2: the linear projection (hodge-pn) -/

section Linear

/-- A generalised inverse: `Ll ∘ S ∘ Ll = Ll`. No rank condition on `Ll`. -/
theorem exists_gen_inverse {n k : ℕ}
    (Ll : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (k + 1) → ℂ)) :
    ∃ S : (Fin (k + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ), ∀ z, Ll (S (Ll z)) = Ll z := by
  obtain ⟨S', hS'⟩ := Ll.rangeRestrict.exists_rightInverse_of_surjective Ll.range_rangeRestrict
  obtain ⟨S, hS⟩ := LinearMap.exists_extend S'
  refine ⟨S, fun z => ?_⟩
  have h1 : S (Ll z) = S' (Ll.rangeRestrict z) := LinearMap.congr_fun hS (Ll.rangeRestrict z)
  have h2 : Ll.rangeRestrict (S' (Ll.rangeRestrict z)) = Ll.rangeRestrict z :=
    LinearMap.congr_fun hS' (Ll.rangeRestrict z)
  rw [h1]
  exact congrArg Subtype.val h2

/-- The rows of `L` as a linear map. -/
noncomputable def rowsLin {n k : ℕ} (L : Fin (k + 1) → Fin (n + 1) → ℂ) :
    (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (k + 1) → ℂ) where
  toFun z := fun j => ∑ i, L j i * z i
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring

theorem rowsLin_apply {n k : ℕ} (L : Fin (k + 1) → Fin (n + 1) → ℂ) (z : Fin (n + 1) → ℂ)
    (j : Fin (k + 1)) : rowsLin L z j = ∑ i, L j i * z i := rfl

variable {n : ℕ}

/-- Matrix entries of a linear endomorphism. -/
noncomputable def mat (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (i a : Fin (n + 1)) : ℂ :=
  M (fun j => if a = j then 1 else 0) i

theorem mat_mulVec (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (z : Fin (n + 1) → ℂ)
    (i : Fin (n + 1)) : ∑ a, mat M i a * z a = M z i := by
  have h := LinearMap.pi_apply_eq_sum_univ M z
  have h2 := congrFun h i
  rw [Finset.sum_apply] at h2
  rw [h2]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [mat, Pi.smul_apply, smul_eq_mul]
  ring

/-- The matrix of `A_t = (1 - t) Id + t M`. -/
noncomputable def Bmat (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (t : ℝ)
    (i a : Fin (n + 1)) : ℂ :=
  (1 - (t : ℂ)) * (if i = a then 1 else 0) + (t : ℂ) * mat M i a

/-- The vector `A_t z`. -/
noncomputable def wvec (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (t : ℝ)
    (z : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  fun i => (1 - (t : ℂ)) * z i + (t : ℂ) * M z i

theorem Bmat_mulVec (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (t : ℝ)
    (z : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : ∑ a, Bmat M t i a * z a = wvec M t z i := by
  have h1 : ∑ a, (if i = a then (1 : ℂ) else 0) * z a = z i := by simp
  calc ∑ a, Bmat M t i a * z a
      = ∑ a, ((1 - (t : ℂ)) * ((if i = a then (1 : ℂ) else 0) * z a)
          + (t : ℂ) * (mat M i a * z a)) :=
        Finset.sum_congr rfl (fun a _ => by simp only [Bmat]; ring)
    _ = (1 - (t : ℂ)) * ∑ a, (if i = a then (1 : ℂ) else 0) * z a
          + (t : ℂ) * ∑ a, mat M i a * z a := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = wvec M t z i := by rw [h1, mat_mulVec]; rfl

/-- The numerator `B x B^*` of the homotopy, entrywise. -/
noncomputable def num (B : Fin (n + 1) → Fin (n + 1) → ℂ) (x : HSpace n) (i j : Fin (n + 1)) : ℂ :=
  ∑ a, ∑ b, B i a * x (a, b) * star (B j b)

theorem num_projPt (B : Fin (n + 1) → Fin (n + 1) → ℂ) (z : Fin (n + 1) → ℂ)
    (i j : Fin (n + 1)) :
    num B (projPt z) i j =
      (∑ a, B i a * z a) * star (∑ b, B j b * z b) / (∑ l, z l * star (z l)) := by
  rw [num, star_sum, Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [projPt, star_mul']
  ring

theorem num_Bmat_projPt (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (t : ℝ)
    (z : Fin (n + 1) → ℂ) (i j : Fin (n + 1)) :
    num (Bmat M t) (projPt z) i j =
      wvec M t z i * star (wvec M t z j) / (∑ l, z l * star (z l)) := by
  rw [num_projPt, Bmat_mulVec, Bmat_mulVec]

/-- The homotopy on matrices: `(x, t) ↦ A_t x A_t^* / tr (A_t x A_t^*)`. -/
noncomputable def Nmap (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (x : HSpace n) (t : ℝ) :
    HSpace n :=
  fun ij => num (Bmat M t) x ij.1 ij.2 / ∑ l, num (Bmat M t) x l l

theorem Nmap_projPt (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (t : ℝ)
    {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) : Nmap M (projPt z) t = projPt (wvec M t z) := by
  funext ij
  have hD := normSum_ne_zero' hz
  show num (Bmat M t) (projPt z) ij.1 ij.2 / ∑ l, num (Bmat M t) (projPt z) l l =
    wvec M t z ij.1 * star (wvec M t z ij.2) / ∑ l, wvec M t z l * star (wvec M t z l)
  simp only [num_Bmat_projPt]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hD]

theorem continuous_num (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (i j : Fin (n + 1)) :
    Continuous (fun q : HSpace n × ℝ => num (Bmat M q.2) q.1 i j) := by
  simp only [num, Bmat]
  first
    | fun_prop
    | continuity

theorem wvec_zero (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (z : Fin (n + 1) → ℂ) :
    wvec M 0 z = z := by
  funext i
  simp [wvec]

theorem wvec_one (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (z : Fin (n + 1) → ℂ) :
    wvec M 1 z = M z := by
  funext i
  simp [wvec]

variable {k : ℕ}

theorem rowsLin_wvec (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) (t : ℝ) (z : Fin (n + 1) → ℂ) :
    rowsLin L (wvec M t z) = rowsLin L z := by
  have hw : wvec M t z = (1 - (t : ℂ)) • z + (t : ℂ) • M z := by
    funext i
    simp [wvec]
  rw [hw, map_add, map_smul, map_smul, hLM z, ← add_smul, sub_add_cancel, one_smul]

theorem wvec_ne_zero (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) (t : ℝ) {z : Fin (n + 1) → ℂ}
    (hLz : rowsLin L z ≠ 0) : wvec M t z ≠ 0 := by
  intro h
  apply hLz
  rw [← rowsLin_wvec L M hLM t z, h, map_zero]

/-- All of projective space, in the projector model. -/
def Pn (n : ℕ) : Set (HSpace n) := {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x}

/-- The complement of the centre `{L z = 0}` of the projection. -/
def Uset (L : Fin (k + 1) → Fin (n + 1) → ℂ) : Set (HSpace n) :=
  {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ rowsLin L z ≠ 0}

/-- The linear subspace `P(fixed points of M)`. -/
def Yset (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) : Set (HSpace n) :=
  {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ M z = z}

theorem Yset_subset (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) : Yset M ⊆ Pn n := by
  rintro x ⟨z, hz, hx, _⟩
  exact ⟨z, hz, hx⟩

/-- The linear equations of `Yset M`: the rows of `M - Id`. -/
noncomputable def eqn (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ a, MvPolynomial.C (mat M i a - if i = a then 1 else 0) * MvPolynomial.X a

theorem eval_eqn (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (z : Fin (n + 1) → ℂ)
    (i : Fin (n + 1)) : MvPolynomial.eval z (eqn M i) = M z i - z i := by
  have h1 : ∑ a, (if i = a then (1 : ℂ) else 0) * z a = z i := by simp
  rw [eqn, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_mul, Finset.sum_sub_distrib,
    mat_mulVec, h1]

theorem projAlg_Yset (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) : ProjAlg n (Yset M) := by
  have key : ∀ z : Fin (n + 1) → ℂ,
      (∀ f ∈ Set.range (eqn M), MvPolynomial.eval z f = 0) ↔ M z = z := by
    intro z
    constructor
    · intro h
      funext i
      have hi := h (eqn M i) ⟨i, rfl⟩
      rw [eval_eqn] at hi
      exact sub_eq_zero.mp hi
    · rintro h f ⟨i, rfl⟩
      rw [eval_eqn, h, sub_self]
  refine ⟨Set.range (eqn M), ?_, ?_⟩
  · rintro f ⟨i, rfl⟩
    exact ⟨1, MvPolynomial.IsHomogeneous.sum _ _ _
      (fun a _ => MvPolynomial.isHomogeneous_C_mul_X _ _)⟩
  · intro x
    constructor
    · rintro ⟨z, hz, hx, hM⟩
      exact ⟨z, hz, hx, (key z).mpr hM⟩
    · rintro ⟨z, hz, hx, hf⟩
      exact ⟨z, hz, hx, (key z).mp hf⟩

theorem smallSupport_Yset (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hker : ∀ z, rowsLin L z = 0 → M z = 0) : SmallSupport n k (Yset M) := by
  refine ⟨projAlg_Yset M, L, ?_⟩
  rintro z hz ⟨w, hw, hwz, hMw⟩
  by_contra hcon
  have hcon' : ∀ j, (∑ i, L j i * z i) = 0 := by
    intro j
    by_contra hj
    exact hcon ⟨j, hj⟩
  apply hw
  have hLw : rowsLin L w = 0 := by
    funext j
    exact dot_eq_zero_of_projPt_eq hw hwz.symm (L j) (hcon' j)
  rw [← hMw]
  exact hker w hLw

theorem Nmap_mem (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) (t : ℝ) {x : HSpace n} (hx : x ∈ Uset L) :
    Nmap M x t ∈ Pn n := by
  obtain ⟨z, hz, rfl, hLz⟩ := hx
  exact ⟨wvec M t z, wvec_ne_zero L M hLM t hLz, (Nmap_projPt M t hz).symm⟩

theorem den_ne_zero (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) (t : ℝ) {x : HSpace n} (hx : x ∈ Uset L) :
    (∑ l, num (Bmat M t) x l l) ≠ 0 := by
  obtain ⟨z, hz, rfl, hLz⟩ := hx
  simp only [num_Bmat_projPt]
  rw [← Finset.sum_div]
  exact div_ne_zero (normSum_ne_zero' (wvec_ne_zero L M hLM t hLz)) (normSum_ne_zero' hz)

theorem continuous_num_sub (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (i j : Fin (n + 1)) :
    Continuous (fun p : ↥unitInterval × ↥(Uset L) =>
      num (Bmat M (p.1 : ℝ)) (p.2 : HSpace n) i j) := by
  have hpair : Continuous (fun p : ↥unitInterval × ↥(Uset L) =>
      (((p.2 : HSpace n), (p.1 : ℝ)) : HSpace n × ℝ)) :=
    (continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst)
  have h := (continuous_num M i j).comp hpair
  simpa only [Function.comp_def] using h

set_option maxHeartbeats 400000 in
theorem continuous_Nmap_on (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) :
    Continuous (fun p : ↥unitInterval × ↥(Uset L) => Nmap M (p.2 : HSpace n) (p.1 : ℝ)) := by
  refine continuous_pi (fun ij => ?_)
  have hnum := continuous_num_sub L M ij.1 ij.2
  have hden : Continuous (fun p : ↥unitInterval × ↥(Uset L) =>
      ∑ l, num (Bmat M (p.1 : ℝ)) (p.2 : HSpace n) l l) :=
    continuous_finsetSum _ (fun l _ => continuous_num_sub L M l l)
  have hne : ∀ p : ↥unitInterval × ↥(Uset L),
      (∑ l, num (Bmat M (p.1 : ℝ)) (p.2 : HSpace n) l l) ≠ 0 :=
    fun p => den_ne_zero L M hLM p.1 p.2.property
  exact Continuous.div hnum hden hne

/-- The homotopy `U × [0,1] → P^n`, as a continuous map. -/
noncomputable def Hmap (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) : C(↥unitInterval × ↥(Uset L), ↥(Pn n)) :=
  ⟨fun p => ⟨Nmap M (p.2 : HSpace n) (p.1 : ℝ), Nmap_mem L M hLM p.1 p.2.property⟩,
    Continuous.subtype_mk (continuous_Nmap_on L M hLM) _⟩

/-- The time-`t` map of the homotopy. -/
noncomputable def fT (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) (t : ↥unitInterval) : C(↥(Uset L), ↥(Pn n)) :=
  ⟨fun x => Hmap L M hLM (t, x),
    (Hmap L M hLM).continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- The homotopy from the inclusion `U ⊆ P^n` to the linear projection onto `P(Fix M)`. -/
noncomputable def retractH (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) :
    ContinuousMap.Homotopy (fT L M hLM 0) (fT L M hLM 1) where
  toContinuousMap := Hmap L M hLM
  map_zero_left := fun _ => rfl
  map_one_left := fun _ => rfl

theorem fT_zero_val (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) (x : ↥(Uset L)) :
    ((fT L M hLM 0 x : ↥(Pn n)) : HSpace n) = (x : HSpace n) := by
  obtain ⟨_, z, hz, rfl, hLz⟩ := x
  show Nmap M (projPt z) (0 : ℝ) = projPt z
  rw [Nmap_projPt M 0 hz, wvec_zero]

theorem fT_one_mem (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) (hMM : ∀ z, M (M z) = M z) (x : ↥(Uset L)) :
    ((fT L M hLM 1 x : ↥(Pn n)) : HSpace n) ∈ Yset M := by
  obtain ⟨_, z, hz, rfl, hLz⟩ := x
  show Nmap M (projPt z) (1 : ℝ) ∈ Yset M
  rw [Nmap_projPt M 1 hz, wvec_one]
  refine ⟨M z, fun h => hLz ?_, rfl, hMM z⟩
  rw [← hLM z, h, map_zero]

end Linear

/-! ## The conclusion of `main` for X = P^n, given homotopy invariance `HI` and the matrix `L` -/

section Core

theorem pn_core_aux
    (HI : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f g : C(A, B)},
      ContinuousMap.Homotopy f g → ∀ {m : ℕ} (c : Chain m A), IsCycle c →
        ∃ b : Chain (m + 1) B, boundary m b = pushChain f c - pushChain g c)
    {n k m : ℕ} (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) (hMM : ∀ z, M (M z) = M z)
    (hker : ∀ z, rowsLin L z = 0 → M z = 0)
    (c : Chain m (HSpace n)) (hcX : ChainIn (Pn n) c) (hcC : IsCycle c)
    (hL : ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → (∃ s, c s ≠ 0 ∧ ∃ t, s t = projPt z) →
      ∃ j, (∑ i, L j i * z i) ≠ 0) :
    ∃ Y : Set (HSpace n), Y ⊆ Pn n ∧ SmallSupport n k Y ∧
      ∃ a : Chain m (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (m + 1) (HSpace n), ChainIn (Pn n) b ∧ boundary m b = c - a := by
  have hcU : ChainIn (Uset L) c := by
    intro s hs t
    obtain ⟨z, hz, hzx⟩ := hcX s hs t
    refine ⟨z, hz, hzx, fun h0 => ?_⟩
    obtain ⟨j, hj⟩ := hL z hz ⟨s, hs, t, hzx.symm⟩
    apply hj
    have h1 := congrFun h0 j
    rw [rowsLin_apply] at h1
    exact h1
  obtain ⟨c', hc'⟩ := chain_lift hcU
  have hc'C : IsCycle c' :=
    isCycle_of_pushChain_injective (inclC (Uset L)) (inclC_injective (Uset L))
      (by rw [hc']; exact hcC)
  obtain ⟨b', hb'⟩ := HI (retractH L M hLM) c' hc'C
  have hcomp : (inclC (Pn n)).comp (fT L M hLM 0) = inclC (Uset L) :=
    ContinuousMap.ext (fun x => fT_zero_val L M hLM x)
  have h0 : pushChain ((inclC (Pn n)).comp (fT L M hLM 0)) c' = c := by
    rw [hcomp, hc']
  refine ⟨Yset M, Yset_subset M, smallSupport_Yset L M hker,
    pushChain ((inclC (Pn n)).comp (fT L M hLM 1)) c',
    chainIn_pushChain_univ _ (fun x => fT_one_mem L M hLM hMM x) c',
    isCycle_pushChain _ hc'C,
    pushChain (inclC (Pn n)) b',
    chainIn_pushChain_univ _ (fun x => x.property) b', ?_⟩
  rw [boundary_pushChain, hb', map_sub, pushChain_comp, pushChain_comp, h0]

/-- Block 2, final form: only homotopy invariance and an avoiding matrix `L` are assumed. -/
theorem pn_core
    (HI : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f g : C(A, B)},
      ContinuousMap.Homotopy f g → ∀ {m : ℕ} (c : Chain m A), IsCycle c →
        ∃ b : Chain (m + 1) B, boundary m b = pushChain f c - pushChain g c)
    {n k m : ℕ} (c : Chain m (HSpace n)) (hcX : ChainIn (Pn n) c) (hcC : IsCycle c)
    (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (hL : ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → (∃ s, c s ≠ 0 ∧ ∃ t, s t = projPt z) →
      ∃ j, (∑ i, L j i * z i) ≠ 0) :
    ∃ Y : Set (HSpace n), Y ⊆ Pn n ∧ SmallSupport n k Y ∧
      ∃ a : Chain m (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (m + 1) (HSpace n), ChainIn (Pn n) b ∧ boundary m b = c - a := by
  obtain ⟨S, hS⟩ := exists_gen_inverse (rowsLin L)
  exact pn_core_aux HI L (S ∘ₗ rowsLin L) (fun z => hS z) (fun z => congrArg S (hS z))
    (fun z h => by
      show S (rowsLin L z) = 0
      rw [h, map_zero])
    c hcX hcC hL

end Core

/-! ## Linear case, core (hodge-linear): the same homotopy, kept inside a linear subspace

The linear subspace is `Yset P = {projPt z | z ≠ 0, P z = z}` for an idempotent linear `P`
(every linear subspace `W` is `Fix P` for a projection `P` onto `W`).
What `pn_core` used about X = P^n: only that the homotopy `A_t = (1 - t) Id + t M` stays in X.
Here this is forced by taking `M = P ∘ S ∘ (L ∘ P)`, so that `P M = M`. -/

section LinSub

variable {n k : ℕ}

theorem wvec_eq (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (t : ℝ)
    (z : Fin (n + 1) → ℂ) : wvec M t z = (1 - (t : ℂ)) • z + (t : ℂ) • M z := by
  funext i
  simp [wvec]

theorem wvec_fix (P M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hPM : ∀ z, P (M z) = M z) (t : ℝ) {z : Fin (n + 1) → ℂ} (hz : P z = z) :
    P (wvec M t z) = wvec M t z := by
  rw [wvec_eq, map_add, map_smul, map_smul, hz, hPM]

/-- The part of the linear subspace `Fix P` away from the centre `{L z = 0}`. -/
def UP (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) : Set (HSpace n) :=
  {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ rowsLin L z ≠ 0 ∧ P z = z}

theorem UP_subset (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) : UP L P ⊆ Uset L := by
  rintro x ⟨z, hz, hx, hL, _⟩
  exact ⟨z, hz, hx, hL⟩

theorem Nmap_memP (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) (hPM : ∀ z, P (M z) = M z)
    (t : ℝ) {x : HSpace n} (hx : x ∈ UP L P) : Nmap M x t ∈ Yset P := by
  obtain ⟨z, hz, rfl, hLz, hPz⟩ := hx
  exact ⟨wvec M t z, wvec_ne_zero L M hLM t hLz, (Nmap_projPt M t hz).symm,
    wvec_fix P M hPM t hPz⟩

theorem continuous_Nmap_onP (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) :
    Continuous (fun p : ↥unitInterval × ↥(UP L P) => Nmap M (p.2 : HSpace n) (p.1 : ℝ)) := by
  have hincl : Continuous (fun p : ↥unitInterval × ↥(UP L P) =>
      ((p.1, (⟨(p.2 : HSpace n), UP_subset L P p.2.property⟩ : ↥(Uset L))) :
        ↥unitInterval × ↥(Uset L))) :=
    continuous_fst.prodMk
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)
  have h := (continuous_Nmap_on L M hLM).comp hincl
  first
    | exact h
    | simpa only [Function.comp_def] using h

/-- The homotopy `(Fix P minus centre) × [0,1] → P(Fix P)`. -/
noncomputable def HmapP (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) (hPM : ∀ z, P (M z) = M z) :
    C(↥unitInterval × ↥(UP L P), ↥(Yset P)) :=
  ⟨fun p => ⟨Nmap M (p.2 : HSpace n) (p.1 : ℝ), Nmap_memP L M P hLM hPM p.1 p.2.property⟩,
    Continuous.subtype_mk (continuous_Nmap_onP L M P hLM) _⟩

noncomputable def fTP (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) (hPM : ∀ z, P (M z) = M z)
    (t : ↥unitInterval) : C(↥(UP L P), ↥(Yset P)) :=
  ⟨fun x => HmapP L M P hLM hPM (t, x),
    (HmapP L M P hLM hPM).continuous.comp (continuous_const.prodMk continuous_id)⟩

noncomputable def retractHP (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) (hPM : ∀ z, P (M z) = M z) :
    ContinuousMap.Homotopy (fTP L M P hLM hPM 0) (fTP L M P hLM hPM 1) where
  toContinuousMap := HmapP L M P hLM hPM
  map_zero_left := fun _ => rfl
  map_one_left := fun _ => rfl

theorem fTP_zero_val (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) (hPM : ∀ z, P (M z) = M z)
    (x : ↥(UP L P)) :
    ((fTP L M P hLM hPM 0 x : ↥(Yset P)) : HSpace n) = (x : HSpace n) := by
  obtain ⟨_, z, hz, rfl, hLz, hPz⟩ := x
  show Nmap M (projPt z) (0 : ℝ) = projPt z
  rw [Nmap_projPt M 0 hz, wvec_zero]

theorem fTP_one_mem (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) (hPM : ∀ z, P (M z) = M z)
    (hMM : ∀ z, M (M z) = M z) (x : ↥(UP L P)) :
    ((fTP L M P hLM hPM 1 x : ↥(Yset P)) : HSpace n) ∈ Yset M := by
  obtain ⟨_, z, hz, rfl, hLz, hPz⟩ := x
  show Nmap M (projPt z) (1 : ℝ) ∈ Yset M
  rw [Nmap_projPt M 1 hz, wvec_one]
  refine ⟨M z, fun h => hLz ?_, rfl, hMM z⟩
  rw [← hLM z, h, map_zero]

/-- The conclusion of `main` for X = `Yset P`, given homotopy invariance, a matrix `L` and an
endomorphism `M` with `L M = L`, `M M = M`, `ker L ⊆ ker M`, `P M = M`. -/
theorem lin_core_aux
    (HI : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f g : C(A, B)},
      ContinuousMap.Homotopy f g → ∀ {m : ℕ} (c : Chain m A), IsCycle c →
        ∃ b : Chain (m + 1) B, boundary m b = pushChain f c - pushChain g c)
    {n k m : ℕ} (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (M P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hLM : ∀ z, rowsLin L (M z) = rowsLin L z) (hMM : ∀ z, M (M z) = M z)
    (hker : ∀ z, rowsLin L z = 0 → M z = 0) (hPM : ∀ z, P (M z) = M z)
    (c : Chain m (HSpace n)) (hcX : ChainIn (Yset P) c) (hcC : IsCycle c)
    (hL : ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → P z = z → (∃ s, c s ≠ 0 ∧ ∃ t, s t = projPt z) →
      rowsLin L z ≠ 0) :
    ∃ Y : Set (HSpace n), Y ⊆ Yset P ∧ SmallSupport n k Y ∧
      ∃ a : Chain m (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (m + 1) (HSpace n), ChainIn (Yset P) b ∧ boundary m b = c - a := by
  have hcU : ChainIn (UP L P) c := by
    intro s hs t
    obtain ⟨z, hz, hzx, hPz⟩ := hcX s hs t
    exact ⟨z, hz, hzx, hL z hz hPz ⟨s, hs, t, hzx.symm⟩, hPz⟩
  obtain ⟨c', hc'⟩ := chain_lift hcU
  have hc'C : IsCycle c' :=
    isCycle_of_pushChain_injective (inclC (UP L P)) (inclC_injective (UP L P))
      (by rw [hc']; exact hcC)
  obtain ⟨b', hb'⟩ := HI (retractHP L M P hLM hPM) c' hc'C
  have hcomp : (inclC (Yset P)).comp (fTP L M P hLM hPM 0) = inclC (UP L P) :=
    ContinuousMap.ext (fun x => fTP_zero_val L M P hLM hPM x)
  have h0 : pushChain ((inclC (Yset P)).comp (fTP L M P hLM hPM 0)) c' = c := by
    rw [hcomp, hc']
  have hYsub : Yset M ⊆ Yset P := by
    rintro x ⟨z, hz, hx, hMz⟩
    refine ⟨z, hz, hx, ?_⟩
    calc P z = P (M z) := by rw [hMz]
      _ = M z := hPM z
      _ = z := hMz
  refine ⟨Yset M, hYsub, smallSupport_Yset L M hker,
    pushChain ((inclC (Yset P)).comp (fTP L M P hLM hPM 1)) c',
    chainIn_pushChain_univ _ (fun x => fTP_one_mem L M P hLM hPM hMM x) c',
    isCycle_pushChain _ hc'C,
    pushChain (inclC (Yset P)) b',
    chainIn_pushChain_univ _ (fun x => x.property) b', ?_⟩
  rw [boundary_pushChain, hb', map_sub, pushChain_comp, pushChain_comp, h0]

/-- Same, with `M` constructed: only `L' ∘ P = L'` and `P ∘ P = P` are assumed. -/
theorem lin_core_mid
    (HI : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f g : C(A, B)},
      ContinuousMap.Homotopy f g → ∀ {m : ℕ} (c : Chain m A), IsCycle c →
        ∃ b : Chain (m + 1) B, boundary m b = pushChain f c - pushChain g c)
    {n k m : ℕ} (L' : Fin (k + 1) → Fin (n + 1) → ℂ)
    (P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hT : ∀ z, rowsLin L' (P z) = rowsLin L' z) (hPP : ∀ z, P (P z) = P z)
    (c : Chain m (HSpace n)) (hcX : ChainIn (Yset P) c) (hcC : IsCycle c)
    (hL : ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → P z = z → (∃ s, c s ≠ 0 ∧ ∃ t, s t = projPt z) →
      rowsLin L' z ≠ 0) :
    ∃ Y : Set (HSpace n), Y ⊆ Yset P ∧ SmallSupport n k Y ∧
      ∃ a : Chain m (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (m + 1) (HSpace n), ChainIn (Yset P) b ∧ boundary m b = c - a := by
  obtain ⟨S, hS⟩ := exists_gen_inverse (rowsLin L')
  refine lin_core_aux HI L' (P ∘ₗ S ∘ₗ rowsLin L') P (fun z => ?_) (fun z => ?_)
    (fun z h => ?_) (fun z => ?_) c hcX hcC hL
  · show rowsLin L' (P (S (rowsLin L' z))) = rowsLin L' z
    rw [hT, hS]
  · show P (S (rowsLin L' (P (S (rowsLin L' z))))) = P (S (rowsLin L' z))
    rw [hT, hS]
  · show P (S (rowsLin L' z)) = 0
    rw [h, map_zero, map_zero]
  · show P (P (S (rowsLin L' z))) = P (S (rowsLin L' z))
    rw [hPP]

/-- The matrix of `L ∘ P`. -/
noncomputable def Lcomp (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) : Fin (k + 1) → Fin (n + 1) → ℂ :=
  fun j i => ∑ a, L j a * mat P a i

theorem rowsLin_Lcomp (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (z : Fin (n + 1) → ℂ) :
    rowsLin (Lcomp L P) z = rowsLin L (P z) := by
  funext j
  show ∑ i, (∑ a, L j a * mat P a i) * z i = ∑ a, L j a * P z a
  calc ∑ i, (∑ a, L j a * mat P a i) * z i
      = ∑ i, ∑ a, L j a * (mat P a i * z i) :=
        Finset.sum_congr rfl (fun i _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun a _ => by ring))
    _ = ∑ a, ∑ i, L j a * (mat P a i * z i) := Finset.sum_comm
    _ = ∑ a, L j a * P z a :=
        Finset.sum_congr rfl (fun a _ => by rw [← Finset.mul_sum, mat_mulVec])

/-- Linear case, final core form: homotopy invariance and an avoiding matrix `L` are assumed. -/
theorem lin_core
    (HI : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f g : C(A, B)},
      ContinuousMap.Homotopy f g → ∀ {m : ℕ} (c : Chain m A), IsCycle c →
        ∃ b : Chain (m + 1) B, boundary m b = pushChain f c - pushChain g c)
    {n k m : ℕ} (P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hPP : ∀ z, P (P z) = P z)
    (c : Chain m (HSpace n)) (hcX : ChainIn (Yset P) c) (hcC : IsCycle c)
    (L : Fin (k + 1) → Fin (n + 1) → ℂ)
    (hL : ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → (∃ s, c s ≠ 0 ∧ ∃ t, s t = projPt z) →
      ∃ j, (∑ i, L j i * z i) ≠ 0) :
    ∃ Y : Set (HSpace n), Y ⊆ Yset P ∧ SmallSupport n k Y ∧
      ∃ a : Chain m (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (m + 1) (HSpace n), ChainIn (Yset P) b ∧ boundary m b = c - a := by
  refine lin_core_mid HI (Lcomp L P) P (fun z => ?_) hPP c hcX hcC (fun z hz hPz hs => ?_)
  · rw [rowsLin_Lcomp, rowsLin_Lcomp, hPP]
  · rw [rowsLin_Lcomp, hPz]
    obtain ⟨j, hj⟩ := hL z hz hs
    intro h0
    apply hj
    have h1 := congrFun h0 j
    rw [rowsLin_apply] at h1
    exact h1

end LinSub




/-! ## Mission step (a): `SmoothProj n n (Pn n)` (hodge-pn) -/

section Smooth

theorem projPt_smul' {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem projAlg_Pn (n : ℕ) : ProjAlg n (Pn n) := by
  refine ⟨∅, ?_, ?_⟩
  · intro f hf
    exact ((Set.mem_empty_iff_false f).mp hf).elim
  · intro x
    constructor
    · rintro ⟨z, hz, hx⟩
      exact ⟨z, hz, hx, fun f hf => ((Set.mem_empty_iff_false f).mp hf).elim⟩
    · rintro ⟨z, hz, hx, _⟩
      exact ⟨z, hz, hx⟩

theorem continuousOn_projPt (n : ℕ) :
    ContinuousOn (projPt (n := n)) ({0}ᶜ : Set (Fin (n + 1) → ℂ)) := by
  apply continuousOn_pi.mpr
  intro ij
  show ContinuousOn (fun z : Fin (n + 1) → ℂ => z ij.1 * star (z ij.2) / ∑ j, z j * star (z j))
    ({0}ᶜ : Set (Fin (n + 1) → ℂ))
  exact ContinuousOn.div (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) (fun z hz => normSum_ne_zero' hz)

theorem one_lt_finrank_vec (n : ℕ) : 1 < Module.finrank ℝ (Fin (n + 1) → ℂ) := by
  have h2 : Module.finrank ℝ (Fin (n + 1) → ℂ) = ∑ _i : Fin (n + 1), 2 := by
    rw [Module.finrank_pi_fintype]
    simp only [Complex.finrank_real_complex]
  rw [h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

theorem isConnected_Pn (n : ℕ) : IsConnected (Pn n) := by
  have hrank : 1 < Module.rank ℝ (Fin (n + 1) → ℂ) := by
    exact Module.one_lt_rank_of_one_lt_finrank (one_lt_finrank_vec n)
  have h := (isConnected_compl_singleton_of_one_lt_rank hrank (0 : Fin (n + 1) → ℂ)).image
    projPt (continuousOn_projPt n)
  have heq : Pn n = projPt '' ({0}ᶜ : Set (Fin (n + 1) → ℂ)) := by
    ext x
    constructor
    · rintro ⟨z, hz, hx⟩
      exact ⟨z, hz, hx⟩
    · rintro ⟨z, hz, hx⟩
      exact ⟨z, hz, hx⟩
  rw [heq]
  exact h

variable {n : ℕ}

/-- The affine chart `u ↦ (u, 1 at place i)`. -/
def gch (i : Fin (n + 1)) (u : Fin n → ℂ) : Fin (n + 1) → ℂ :=
  Fin.insertNth i (1 : ℂ) u

theorem gch_same (i : Fin (n + 1)) (u : Fin n → ℂ) : gch i u i = 1 := by
  simp [gch]

theorem gch_succ (i : Fin (n + 1)) (u : Fin n → ℂ) (a : Fin n) :
    gch i u (i.succAbove a) = u a := by
  simp [gch]

theorem gch_ne (i : Fin (n + 1)) (u : Fin n → ℂ) : gch i u ≠ 0 := by
  intro h
  have h1 := congrFun h i
  rw [gch_same] at h1
  exact one_ne_zero h1

theorem gch_coord_diffR (i l : Fin (n + 1)) :
    Differentiable ℝ (fun u : Fin n → ℂ => gch i u l) := by
  rcases Fin.eq_self_or_eq_succAbove i l with h | ⟨a, h⟩
  · rw [h]
    simp only [gch_same]
    exact differentiable_const _
  · rw [h]
    simp only [gch_succ]
    exact differentiable_apply a

theorem gch_coord_diffC (i l : Fin (n + 1)) :
    Differentiable ℂ (fun u : Fin n → ℂ => gch i u l) := by
  rcases Fin.eq_self_or_eq_succAbove i l with h | ⟨a, h⟩
  · rw [h]
    simp only [gch_same]
    exact differentiable_const _
  · rw [h]
    simp only [gch_succ]
    exact differentiable_apply a

theorem gch_diffC (i : Fin (n + 1)) : Differentiable ℂ (gch (n := n) i) :=
  differentiable_pi.mpr (fun l => gch_coord_diffC i l)

theorem projPt_gch_diag_ne (i : Fin (n + 1)) (u : Fin n → ℂ) : projPt (gch i u) (i, i) ≠ 0 := by
  have h1 : gch i u i ≠ 0 := by
    rw [gch_same]
    exact one_ne_zero
  show gch i u i * star (gch i u i) / (∑ j, gch i u j * star (gch i u j)) ≠ 0
  exact div_ne_zero (mul_ne_zero h1 (star_ne_zero.mpr h1)) (normSum_ne_zero' (gch_ne i u))

theorem differentiableAt_fchart (i : Fin (n + 1)) (u : Fin n → ℂ) :
    DifferentiableAt ℝ (fun t : Fin n → ℂ => projPt (gch i t)) u := by
  apply differentiableAt_pi.mpr
  intro ij
  show DifferentiableAt ℝ (fun t : Fin n → ℂ =>
    gch i t ij.1 * star (gch i t ij.2) / ∑ l, gch i t l * star (gch i t l)) u
  simp only [div_eq_mul_inv]
  have hg : ∀ l, DifferentiableAt ℝ (fun t : Fin n → ℂ => gch i t l) u :=
    fun l => (gch_coord_diffR i l).differentiableAt
  have hden : DifferentiableAt ℝ (fun t : Fin n → ℂ => ∑ l, gch i t l * star (gch i t l)) u :=
    DifferentiableAt.fun_sum (fun l _ => (hg l).mul (hg l).star)
  exact ((hg ij.1).mul (hg ij.2).star).mul (hden.inv (normSum_ne_zero' (gch_ne i u)))

/-- The inverse chart. -/
noncomputable def hchart (i : Fin (n + 1)) (x : HSpace n) : Fin n → ℂ :=
  fun a => x (i.succAbove a, i) / x (i, i)

theorem differentiableAt_hchart (i : Fin (n + 1)) {x : HSpace n} (hx : x (i, i) ≠ 0) :
    DifferentiableAt ℝ (hchart i) x := by
  apply differentiableAt_pi.mpr
  intro a
  show DifferentiableAt ℝ (fun y : HSpace n => y (i.succAbove a, i) / y (i, i)) x
  simp only [div_eq_mul_inv]
  have h1 : DifferentiableAt ℝ (fun y : HSpace n => y (i.succAbove a, i)) x :=
    differentiableAt_apply (i.succAbove a, i) x
  have h2 : DifferentiableAt ℝ (fun y : HSpace n => y (i, i)) x :=
    differentiableAt_apply (i, i) x
  exact h1.mul (h2.inv hx)

theorem continuousOn_hchart (i : Fin (n + 1)) :
    ContinuousOn (hchart i) (Pn n ∩ {x : HSpace n | x (i, i) ≠ 0}) := by
  apply continuousOn_pi.mpr
  intro a
  show ContinuousOn (fun y : HSpace n => y (i.succAbove a, i) / y (i, i))
    (Pn n ∩ {x : HSpace n | x (i, i) ≠ 0})
  exact ContinuousOn.div (continuous_apply _).continuousOn (continuous_apply _).continuousOn
    (fun x hx => hx.2)

theorem hchart_fchart (i : Fin (n + 1)) (u : Fin n → ℂ) : hchart i (projPt (gch i u)) = u := by
  funext a
  have hD := normSum_ne_zero' (gch_ne i u)
  show gch i u (i.succAbove a) * star (gch i u i) / (∑ j, gch i u j * star (gch i u j)) /
    (gch i u i * star (gch i u i) / (∑ j, gch i u j * star (gch i u j))) = u a
  rw [div_div_div_cancel_right₀ hD, gch_same, gch_succ, star_one, mul_one, mul_one, div_one]

theorem fchart_fderiv_injective (i : Fin (n + 1)) (u : Fin n → ℂ) :
    Function.Injective (fderiv ℝ (fun t : Fin n → ℂ => projPt (gch i t)) u) := by
  have hf := differentiableAt_fchart i u
  have hh : DifferentiableAt ℝ (hchart i) ((fun t : Fin n → ℂ => projPt (gch i t)) u) :=
    differentiableAt_hchart i (projPt_gch_diag_ne i u)
  have hid : hchart i ∘ (fun t : Fin n → ℂ => projPt (gch i t)) = id :=
    funext (fun t => hchart_fchart i t)
  have hcomp := fderiv_comp u hh hf
  rw [hid, fderiv_id] at hcomp
  intro v w hvw
  have h1 := congrArg (fun T : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) => T v) hcomp
  have h2 := congrArg (fun T : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) => T w) hcomp
  calc v = (fderiv ℝ (hchart i) ((fun t : Fin n → ℂ => projPt (gch i t)) u))
            ((fderiv ℝ (fun t : Fin n → ℂ => projPt (gch i t)) u) v) := h1
    _ = (fderiv ℝ (hchart i) ((fun t : Fin n → ℂ => projPt (gch i t)) u))
            ((fderiv ℝ (fun t : Fin n → ℂ => projPt (gch i t)) u) w) := by rw [hvw]
    _ = w := h2.symm

/-- **Projective space is a smooth projective variety of dimension n, in the sense of
`statement.lean`.** -/
theorem smoothProj_Pn (n : ℕ) : SmoothProj n n (Pn n) := by
  refine ⟨projAlg_Pn n, isConnected_Pn n, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  refine ⟨Set.univ, {x : HSpace n | x (i, i) ≠ 0}, gch i, hchart i,
    ⟨isOpen_univ, (gch_diffC i).differentiableOn,
      fun u _ => ⟨gch_ne i u, gch i u, gch_ne i u, rfl⟩⟩,
    isOpen_ne_fun (continuous_apply (i, i)) continuous_const, ?_, ?_,
    continuousOn_hchart i, fun u _ => hchart_fchart i u,
    fun u _ => fchart_fderiv_injective i u⟩
  · show projPt z (i, i) ≠ 0
    exact div_ne_zero (mul_ne_zero hi (star_ne_zero.mpr hi)) (normSum_ne_zero' hz)
  · ext x
    constructor
    · rintro ⟨u, _, rfl⟩
      exact ⟨⟨gch i u, gch_ne i u, rfl⟩, projPt_gch_diag_ne i u⟩
    · rintro ⟨⟨w, hw, rfl⟩, hV⟩
      have hV' : projPt w (i, i) ≠ 0 := hV
      have hwi : w i ≠ 0 := by
        intro h0
        apply hV'
        show w i * star (w i) / (∑ j, w j * star (w j)) = 0
        rw [h0, zero_mul, zero_div]
      refine ⟨fun a => w (i.succAbove a) / w i, Set.mem_univ _, ?_⟩
      have hg : gch i (fun a => w (i.succAbove a) / w i) = (w i)⁻¹ • w := by
        funext l
        rcases Fin.eq_self_or_eq_succAbove i l with h | ⟨a, h⟩
        · rw [h, gch_same, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hwi]
        · rw [h, gch_succ, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      show projPt (gch i (fun a => w (i.succAbove a) / w i)) = projPt w
      rw [hg]
      exact projPt_smul' w (inv_ne_zero hwi)

end Smooth

/-! ## Linear case: `SmoothProj n d (Yset (J ∘ₗ R))` (hodge-linear)

`J : ℂ^(d+1) → ℂ^(n+1)` linear with a linear left inverse `R` (`R (J w) = w`). The linear
subspace is `P(range J) = Yset (J ∘ₗ R)`. Charts: `u ↦ projPt (J (insertNth i 1 u))`, inverse
chart read off the matrix `R x R^*`. -/

section SmoothLin

/-- Matrix entries of a linear map between coordinate spaces (rectangular version of `mat`). -/
noncomputable def matG {p q : ℕ} (M : (Fin q → ℂ) →ₗ[ℂ] (Fin p → ℂ)) (i : Fin p) (a : Fin q) : ℂ :=
  M (fun j => if a = j then 1 else 0) i

theorem matG_mulVec {p q : ℕ} (M : (Fin q → ℂ) →ₗ[ℂ] (Fin p → ℂ)) (z : Fin q → ℂ)
    (i : Fin p) : ∑ a, matG M i a * z a = M z i := by
  have h := LinearMap.pi_apply_eq_sum_univ M z
  have h2 := congrFun h i
  rw [Finset.sum_apply] at h2
  rw [h2]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [matG, Pi.smul_apply, smul_eq_mul]
  ring

variable {n d : ℕ}

/-- `B x B^*` for a rectangular `B`, entrywise. -/
noncomputable def numG (B : Fin (d + 1) → Fin (n + 1) → ℂ) (x : HSpace n)
    (i j : Fin (d + 1)) : ℂ :=
  ∑ a, ∑ b, B i a * x (a, b) * star (B j b)

theorem numG_projPt (B : Fin (d + 1) → Fin (n + 1) → ℂ) (z : Fin (n + 1) → ℂ)
    (i j : Fin (d + 1)) :
    numG B (projPt z) i j =
      (∑ a, B i a * z a) * star (∑ b, B j b * z b) / (∑ l, z l * star (z l)) := by
  rw [numG, star_sum, Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [projPt, star_mul']
  ring

theorem numG_mat_projPt (R : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ))
    (z : Fin (n + 1) → ℂ) (p q : Fin (d + 1)) :
    numG (matG R) (projPt z) p q = R z p * star (R z q) / (∑ l, z l * star (z l)) := by
  rw [numG_projPt, matG_mulVec, matG_mulVec]

theorem differentiable_numG (B : Fin (d + 1) → Fin (n + 1) → ℂ) (p q : Fin (d + 1)) :
    Differentiable ℝ (fun y : HSpace n => numG B y p q) := by
  intro x
  show DifferentiableAt ℝ (fun y : HSpace n => ∑ a, ∑ b, B p a * y (a, b) * star (B q b)) x
  have hc1 : ∀ c : ℂ, DifferentiableAt ℝ (fun _ : HSpace n => c) x :=
    fun c => differentiableAt_const c
  have hap : ∀ a b, DifferentiableAt ℝ (fun y : HSpace n => y (a, b)) x :=
    fun a b => differentiableAt_apply (a, b) x
  have h1 : ∀ a b, DifferentiableAt ℝ
      (fun y : HSpace n => B p a * y (a, b) * star (B q b)) x :=
    fun a b => ((hc1 (B p a)).mul (hap a b)).mul (hc1 (star (B q b)))
  exact DifferentiableAt.fun_sum (fun a _ => DifferentiableAt.fun_sum (fun b _ => h1 a b))

theorem J_ne (J : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (R : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ)) (hRJ : ∀ w, R (J w) = w)
    {w : Fin (d + 1) → ℂ} (hw : w ≠ 0) : J w ≠ 0 := by
  intro h
  exact hw ((hRJ w).symm.trans (by rw [h, map_zero]))

theorem Jg_ne (J : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (R : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ)) (hRJ : ∀ w, R (J w) = w)
    (i : Fin (d + 1)) (u : Fin d → ℂ) : J (gch i u) ≠ 0 :=
  J_ne J R hRJ (gch_ne i u)

theorem Jg_coord_diffR (J : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (i : Fin (d + 1))
    (l : Fin (n + 1)) (u : Fin d → ℂ) :
    DifferentiableAt ℝ (fun t : Fin d → ℂ => J (gch i t) l) u := by
  have h : (fun t : Fin d → ℂ => J (gch i t) l) = fun t => ∑ a, matG J l a * gch i t a :=
    funext (fun t => (matG_mulVec J (gch i t) l).symm)
  rw [h]
  have hc1 : ∀ c : ℂ, DifferentiableAt ℝ (fun _ : Fin d → ℂ => c) u :=
    fun c => differentiableAt_const c
  have hga : ∀ a, DifferentiableAt ℝ (fun t : Fin d → ℂ => gch i t a) u :=
    fun a => (gch_coord_diffR i a).differentiableAt
  exact DifferentiableAt.fun_sum (fun a _ => (hc1 (matG J l a)).mul (hga a))

theorem Jg_diffC (J : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (i : Fin (d + 1)) :
    Differentiable ℂ (fun t : Fin d → ℂ => J (gch i t)) := by
  apply differentiable_pi.mpr
  intro l
  show Differentiable ℂ (fun t : Fin d → ℂ => J (gch i t) l)
  have h : (fun t : Fin d → ℂ => J (gch i t) l) = fun t => ∑ a, matG J l a * gch i t a :=
    funext (fun t => (matG_mulVec J (gch i t) l).symm)
  rw [h]
  intro u
  have hc1 : ∀ c : ℂ, DifferentiableAt ℂ (fun _ : Fin d → ℂ => c) u :=
    fun c => differentiableAt_const c
  have hga : ∀ a, DifferentiableAt ℂ (fun t : Fin d → ℂ => gch i t a) u :=
    fun a => (gch_coord_diffC i a).differentiableAt
  exact DifferentiableAt.fun_sum (fun a _ => (hc1 (matG J l a)).mul (hga a))

theorem differentiableAt_fchartJ (J : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (R : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ)) (hRJ : ∀ w, R (J w) = w)
    (i : Fin (d + 1)) (u : Fin d → ℂ) :
    DifferentiableAt ℝ (fun t : Fin d → ℂ => projPt (J (gch i t))) u := by
  apply differentiableAt_pi.mpr
  intro ij
  show DifferentiableAt ℝ (fun t : Fin d → ℂ =>
    J (gch i t) ij.1 * star (J (gch i t) ij.2) / ∑ l, J (gch i t) l * star (J (gch i t) l)) u
  simp only [div_eq_mul_inv]
  have hg : ∀ l, DifferentiableAt ℝ (fun t : Fin d → ℂ => J (gch i t) l) u :=
    fun l => Jg_coord_diffR J i l u
  have hden : DifferentiableAt ℝ
      (fun t : Fin d → ℂ => ∑ l, J (gch i t) l * star (J (gch i t) l)) u :=
    DifferentiableAt.fun_sum (fun l _ => (hg l).mul (hg l).star)
  exact ((hg ij.1).mul (hg ij.2).star).mul (hden.inv (normSum_ne_zero' (Jg_ne J R hRJ i u)))

/-- The inverse chart: affine coordinates of `R z`, read off `R x R^*`. -/
noncomputable def hchG (R : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ)) (i : Fin (d + 1))
    (x : HSpace n) : Fin d → ℂ :=
  fun a => numG (matG R) x (i.succAbove a) i / numG (matG R) x i i

theorem differentiableAt_hchG (R : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ))
    (i : Fin (d + 1)) {x : HSpace n} (hx : numG (matG R) x i i ≠ 0) :
    DifferentiableAt ℝ (hchG R i) x := by
  apply differentiableAt_pi.mpr
  intro a
  show DifferentiableAt ℝ
    (fun y : HSpace n => numG (matG R) y (i.succAbove a) i / numG (matG R) y i i) x
  simp only [div_eq_mul_inv]
  have h1 : DifferentiableAt ℝ (fun y : HSpace n => numG (matG R) y (i.succAbove a) i) x :=
    differentiable_numG (matG R) (i.succAbove a) i x
  have h2 : DifferentiableAt ℝ (fun y : HSpace n => numG (matG R) y i i) x :=
    differentiable_numG (matG R) i i x
  exact h1.mul (h2.inv hx)

theorem numG_diag_ne (J : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (R : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ)) (hRJ : ∀ w, R (J w) = w)
    (i : Fin (d + 1)) (u : Fin d → ℂ) :
    numG (matG R) (projPt (J (gch i u))) i i ≠ 0 := by
  rw [numG_mat_projPt, hRJ, gch_same]
  exact div_ne_zero (mul_ne_zero one_ne_zero (star_ne_zero.mpr one_ne_zero))
    (normSum_ne_zero' (Jg_ne J R hRJ i u))

theorem hchG_fchart (J : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (R : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ)) (hRJ : ∀ w, R (J w) = w)
    (i : Fin (d + 1)) (u : Fin d → ℂ) : hchG R i (projPt (J (gch i u))) = u := by
  funext a
  have hD := normSum_ne_zero' (Jg_ne J R hRJ i u)
  show numG (matG R) (projPt (J (gch i u))) (i.succAbove a) i /
    numG (matG R) (projPt (J (gch i u))) i i = u a
  rw [numG_mat_projPt, numG_mat_projPt, hRJ, div_div_div_cancel_right₀ hD, gch_same, gch_succ,
    star_one, mul_one, mul_one, div_one]

theorem fchartJ_fderiv_injective (J : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (R : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ)) (hRJ : ∀ w, R (J w) = w)
    (i : Fin (d + 1)) (u : Fin d → ℂ) :
    Function.Injective (fderiv ℝ (fun t : Fin d → ℂ => projPt (J (gch i t))) u) := by
  have hf := differentiableAt_fchartJ J R hRJ i u
  have hh : DifferentiableAt ℝ (hchG R i) ((fun t : Fin d → ℂ => projPt (J (gch i t))) u) :=
    differentiableAt_hchG R i (numG_diag_ne J R hRJ i u)
  have hid : hchG R i ∘ (fun t : Fin d → ℂ => projPt (J (gch i t))) = id :=
    funext (fun t => hchG_fchart J R hRJ i t)
  have hcomp := fderiv_comp u hh hf
  rw [hid, fderiv_id] at hcomp
  intro v w hvw
  have h1 := congrArg (fun T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => T v) hcomp
  have h2 := congrArg (fun T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => T w) hcomp
  calc v = (fderiv ℝ (hchG R i) ((fun t : Fin d → ℂ => projPt (J (gch i t))) u))
            ((fderiv ℝ (fun t : Fin d → ℂ => projPt (J (gch i t))) u) v) := h1
    _ = (fderiv ℝ (hchG R i) ((fun t : Fin d → ℂ => projPt (J (gch i t))) u))
            ((fderiv ℝ (fun t : Fin d → ℂ => projPt (J (gch i t))) u) w) := by rw [hvw]
    _ = w := h2.symm

theorem isConnected_YsetJR (J : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (R : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ)) (hRJ : ∀ w, R (J w) = w) :
    IsConnected (Yset (J ∘ₗ R)) := by
  have hrank : 1 < Module.rank ℝ (Fin (d + 1) → ℂ) :=
    Module.one_lt_rank_of_one_lt_finrank (one_lt_finrank_vec d)
  have hJc : Continuous (fun w : Fin (d + 1) → ℂ => J w) :=
    LinearMap.continuous_of_finiteDimensional J
  have hcont : ContinuousOn (fun w : Fin (d + 1) → ℂ => projPt (J w))
      ({0}ᶜ : Set (Fin (d + 1) → ℂ)) :=
    (continuousOn_projPt n).comp hJc.continuousOn (fun w hw => J_ne J R hRJ hw)
  have h := (isConnected_compl_singleton_of_one_lt_rank hrank (0 : Fin (d + 1) → ℂ)).image
    (fun w : Fin (d + 1) → ℂ => projPt (J w)) hcont
  have heq : Yset (J ∘ₗ R) =
      (fun w : Fin (d + 1) → ℂ => projPt (J w)) '' ({0}ᶜ : Set (Fin (d + 1) → ℂ)) := by
    ext x
    constructor
    · rintro ⟨z, hz, hx, hP⟩
      have hP' : J (R z) = z := hP
      have hRz : R z ≠ 0 := by
        intro h0
        exact hz (hP'.symm.trans (by rw [h0, map_zero]))
      refine ⟨R z, hRz, ?_⟩
      show projPt (J (R z)) = x
      rw [hP']
      exact hx
    · rintro ⟨w, hw, hx⟩
      refine ⟨J w, J_ne J R hRJ hw, hx, ?_⟩
      show J (R (J w)) = J w
      rw [hRJ]
  rw [heq]
  exact h

/-- **A linear subspace of projective space is a smooth projective variety of dimension d,
in the sense of `statement.lean`.** -/
theorem smoothProj_YsetJR (J : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (R : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ)) (hRJ : ∀ w, R (J w) = w) :
    SmoothProj n d (Yset (J ∘ₗ R)) := by
  refine ⟨projAlg_Yset (J ∘ₗ R), isConnected_YsetJR J R hRJ, ?_⟩
  rintro x ⟨z, hz, rfl, hP⟩
  have hP' : J (R z) = z := hP
  have hRz : R z ≠ 0 := by
    intro h0
    exact hz (hP'.symm.trans (by rw [h0, map_zero]))
  obtain ⟨i, hi⟩ : ∃ i, R z i ≠ 0 := by
    by_contra! h
    exact hRz (funext h)
  have hmem : ∀ u : Fin d → ℂ, projPt (J (gch i u)) ∈ Yset (J ∘ₗ R) := by
    intro u
    refine ⟨J (gch i u), Jg_ne J R hRJ i u, rfl, ?_⟩
    show J (R (J (gch i u))) = J (gch i u)
    rw [hRJ]
  refine ⟨Set.univ, {x : HSpace n | numG (matG R) x i i ≠ 0}, fun u => J (gch i u), hchG R i,
    ⟨isOpen_univ, (Jg_diffC J i).differentiableOn,
      fun u _ => ⟨Jg_ne J R hRJ i u, hmem u⟩⟩,
    isOpen_ne_fun (differentiable_numG (matG R) i i).continuous continuous_const, ?_, ?_, ?_,
    fun u _ => hchG_fchart J R hRJ i u,
    fun u _ => fchartJ_fderiv_injective J R hRJ i u⟩
  · show numG (matG R) (projPt z) i i ≠ 0
    rw [numG_mat_projPt]
    exact div_ne_zero (mul_ne_zero hi (star_ne_zero.mpr hi)) (normSum_ne_zero' hz)
  · ext x
    constructor
    · rintro ⟨u, _, rfl⟩
      exact ⟨hmem u, numG_diag_ne J R hRJ i u⟩
    · rintro ⟨⟨w, hw', rfl, hPw⟩, hV⟩
      have hPw' : J (R w) = w := hPw
      have hV' : numG (matG R) (projPt w) i i ≠ 0 := hV
      have hwi : R w i ≠ 0 := by
        intro h0
        apply hV'
        rw [numG_mat_projPt, h0, zero_mul, zero_div]
      refine ⟨fun a => R w (i.succAbove a) / R w i, Set.mem_univ _, ?_⟩
      have hg : gch i (fun a => R w (i.succAbove a) / R w i) = (R w i)⁻¹ • R w := by
        funext l
        rcases Fin.eq_self_or_eq_succAbove i l with h | ⟨a, h⟩
        · rw [h, gch_same, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hwi]
        · rw [h, gch_succ, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      show projPt (J (gch i (fun a => R w (i.succAbove a) / R w i))) = projPt w
      rw [hg, map_smul, projPt_smul' _ (inv_ne_zero hwi), hPw']
  · apply continuousOn_pi.mpr
    intro a
    show ContinuousOn
      (fun y : HSpace n => numG (matG R) y (i.succAbove a) i / numG (matG R) y i i)
      (Yset (J ∘ₗ R) ∩ {x : HSpace n | numG (matG R) x i i ≠ 0})
    exact ContinuousOn.div (differentiable_numG (matG R) (i.succAbove a) i).continuous.continuousOn
      (differentiable_numG (matG R) i i).continuous.continuousOn (fun x hx => hx.2)

end SmoothLin


/-! ## The bridge to Mathlib's singular chain complex -/

section Bridge
open CategoryTheory

/-- The singular simplicial set of `W`. -/
noncomputable abbrev SS (W : Type) [TopologicalSpace W] : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of W)

/-- The coefficient object `ℚ`. -/
noncomputable abbrev QQ : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- Mathlib's singular chain complex of `W` with rational coefficients. -/
noncomputable abbrev MC (W : Type) [TopologicalSpace W] : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  SSet.chainComplex (SS W) QQ

variable {W : Type} [TopologicalSpace W]

/-- A home-made simplex as a simplex of the singular simplicial set. -/
noncomputable def enc {j : ℕ} (s : Simplex j W) :
    (SS W).obj (Opposite.op (SimplexCategory.mk j)) :=
  (TopCat.toSSetObjEquiv (TopCat.of W) (Opposite.op (SimplexCategory.mk j))).symm s

/-- A simplex of the singular simplicial set as a home-made simplex. -/
noncomputable def dec {j : ℕ} (x : (SS W).obj (Opposite.op (SimplexCategory.mk j))) :
    Simplex j W :=
  TopCat.toSSetObjEquiv (TopCat.of W) (Opposite.op (SimplexCategory.mk j)) x

theorem dec_enc {j : ℕ} (s : Simplex j W) : dec (enc s) = s := by
  first
    | exact Equiv.apply_symm_apply _ s
    | simp [dec, enc]

theorem enc_dec {j : ℕ} (x : (SS W).obj (Opposite.op (SimplexCategory.mk j))) :
    enc (dec x) = x := by
  first
    | exact Equiv.symm_apply_apply _ x
    | simp [dec, enc]

theorem delta_enc {j : ℕ} (s : Simplex (j + 1) W) (i : Fin (j + 2)) :
    (SS W).δ i (enc s) = enc (simplexFace s i) := by
  first
    | rfl
    | exact TopCat.toSSetObjEquiv_symm_naturality (X := TopCat.of W) (SimplexCategory.δ i) s

theorem dec_delta {j : ℕ} (x : (SS W).obj (Opposite.op (SimplexCategory.mk (j + 1))))
    (i : Fin (j + 2)) : dec ((SS W).δ i x) = simplexFace (dec x) i := by
  have h := delta_enc (dec x) i
  rw [enc_dec] at h
  rw [h, dec_enc]

theorem map_enc {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) {j : ℕ}
    (s : Simplex j A) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op (SimplexCategory.mk j)) (enc s) =
      enc (f.comp s) := by
  first
    | rfl
    | (apply (TopCat.toSSetObjEquiv (TopCat.of B) (Opposite.op (SimplexCategory.mk j))).injective
       ext z
       rfl)

/-- The generator of Mathlib's chain module attached to a simplex. -/
noncomputable def gen {j : ℕ} (x : (SS W).obj (Opposite.op (SimplexCategory.mk j))) :
    ((MC W).X j : Type) :=
  (SSet.ιChainComplex (SS W) (R := QQ) x).hom (1 : ℚ)

/-- Home-made chains to Mathlib chains. -/
noncomputable def Psi (W : Type) [TopologicalSpace W] (j : ℕ) :
    Chain j W →ₗ[ℚ] ((MC W).X j : Type) :=
  Finsupp.linearCombination ℚ (fun s : Simplex j W => gen (enc s))

theorem Psi_single {j : ℕ} (s : Simplex j W) (q : ℚ) :
    Psi W j (Finsupp.single s q) = q • gen (enc s) := by
  simp only [Psi, Finsupp.linearCombination_single]

/-- Mathlib chains to home-made chains. -/
noncomputable def rho (W : Type) [TopologicalSpace W] (j : ℕ) :
    (MC W).X j ⟶ ModuleCat.of ℚ (Chain j W) :=
  Limits.Cofan.IsColimit.desc (SSet.isColimitChainComplexXCofan (SS W) QQ j)
    (fun x => ModuleCat.ofHom (Finsupp.lsingle (dec x) : ℚ →ₗ[ℚ] Chain j W))

theorem rho_gen {j : ℕ} (x : (SS W).obj (Opposite.op (SimplexCategory.mk j))) :
    (rho W j).hom (gen x) = Finsupp.single (dec x) (1 : ℚ) := by
  have h := Limits.Cofan.IsColimit.fac (SSet.isColimitChainComplexXCofan (SS W) QQ j)
    (fun x => ModuleCat.ofHom (Finsupp.lsingle (dec x) : ℚ →ₗ[ℚ] Chain j W)) x
  have h2 := congrArg (fun m : QQ ⟶ ModuleCat.of ℚ (Chain j W) => m.hom (1 : ℚ)) h
  first
    | exact h2
    | (simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        Finsupp.lsingle_apply] at h2
       exact h2)
    | simpa [gen, rho] using h2

theorem hom_ext_gen {j : ℕ} {T : ModuleCat.{0} ℚ} {f g : (MC W).X j ⟶ T}
    (h : ∀ x, f.hom (gen x) = g.hom (gen x)) : f = g := by
  apply SSet.chainComplex_hom_ext
  intro x
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  first
    | exact h x
    | simpa [gen] using h x

theorem modcat_sum_zsmul_apply {M N : ModuleCat.{0} ℚ} {ι : Type} (s : Finset ι) (n : ι → ℤ)
    (f : ι → (M ⟶ N)) (v : M) :
    (∑ i ∈ s, n i • f i).hom v = ∑ i ∈ s, ((n i : ℤ) : ℚ) • (f i).hom v := by
  first
    | (rw [ModuleCat.hom_sum, LinearMap.sum_apply]
       refine Finset.sum_congr rfl (fun i _ => ?_)
       exact (Int.cast_smul_eq_zsmul ℚ (n i) ((f i).hom v)).symm)
    | simp [Int.cast_smul_eq_zsmul]

theorem d_gen {j : ℕ} (x : (SS W).obj (Opposite.op (SimplexCategory.mk (j + 1)))) :
    ((MC W).d (j + 1) j).hom (gen x) =
      ∑ i : Fin (j + 2), ((-1 : ℚ) ^ i.val) • gen ((SS W).δ i x) := by
  have h := SSet.ιChainComplex_d (X := SS W) (R := QQ) x
  calc ((MC W).d (j + 1) j).hom (gen x)
      = (∑ i : Fin (j + 2), ((-1 : ℤ) ^ i.val) •
          SSet.ιChainComplex (SS W) (R := QQ) ((SS W).δ i x)).hom (1 : ℚ) :=
        congrArg (fun m : QQ ⟶ (MC W).X j => m.hom (1 : ℚ)) h
    _ = ∑ i : Fin (j + 2), ((((-1 : ℤ) ^ i.val : ℤ)) : ℚ) •
          (SSet.ιChainComplex (SS W) (R := QQ) ((SS W).δ i x)).hom (1 : ℚ) :=
        modcat_sum_zsmul_apply Finset.univ (fun i : Fin (j + 2) => (-1 : ℤ) ^ i.val)
          (fun i : Fin (j + 2) => SSet.ιChainComplex (SS W) (R := QQ) ((SS W).δ i x)) (1 : ℚ)
    _ = ∑ i : Fin (j + 2), ((-1 : ℚ) ^ i.val) • gen ((SS W).δ i x) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        first
          | (simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, gen])
          | (rw [Int.cast_pow, Int.cast_neg, Int.cast_one]; rfl)
          | (push_cast; rfl)

theorem map_gen {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) {j : ℕ}
    (x : (SS A).obj (Opposite.op (SimplexCategory.mk j))) :
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) QQ).f j).hom (gen x) =
      gen ((TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op (SimplexCategory.mk j)) x) :=
  congrArg (fun m : QQ ⟶ (MC B).X j => m.hom (1 : ℚ))
    (SSet.ι_chainComplexMap_f (X := SS A) (Y := SS B)
      (f := TopCat.toSSet.map (TopCat.ofHom f)) (R := QQ) x)

theorem d_Psi {j : ℕ} (c : Chain (j + 1) W) :
    ((MC W).d (j + 1) j).hom (Psi W (j + 1) c) = Psi W j (boundary j c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s q =>
    rw [Psi_single, map_smul, d_gen, pn_boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Psi_single, delta_enc]

theorem d_rho (W : Type) [TopologicalSpace W] (j : ℕ) :
    (MC W).d (j + 1) j ≫ rho W j =
      rho W (j + 1) ≫ ModuleCat.ofHom (boundary j : Chain (j + 1) W →ₗ[ℚ] Chain j W) := by
  apply hom_ext_gen
  intro x
  show (rho W j).hom (((MC W).d (j + 1) j).hom (gen x)) = boundary j ((rho W (j + 1)).hom (gen x))
  rw [d_gen, map_sum, rho_gen, pn_boundary_single, one_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, rho_gen, dec_delta, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem rho_d {j : ℕ} (y : ((MC W).X (j + 1) : Type)) :
    (rho W j).hom (((MC W).d (j + 1) j).hom y) = boundary j ((rho W (j + 1)).hom y) :=
  congrArg (fun m : (MC W).X (j + 1) ⟶ ModuleCat.of ℚ (Chain j W) => m.hom y) (d_rho W j)

theorem rho_map_Psi {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) {j : ℕ}
    (c : Chain j A) :
    (rho B j).hom (((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) QQ).f j).hom
      (Psi A j c)) = pushChain f c := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s q =>
    rw [Psi_single, map_smul, map_smul, map_gen, map_enc, rho_gen, dec_enc, pushChain_single,
      Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **Homotopy invariance for the home-made chains.** Homotopic maps send a cycle of positive
degree to homologous chains. -/
theorem homotopy_boundary {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f g : C(A, B)}
    (F : ContinuousMap.Homotopy f g) {j : ℕ} (c : Chain (j + 1) A) (hc : boundary j c = 0) :
    ∃ b : Chain (j + 1 + 1) B, boundary (j + 1) b = pushChain f c - pushChain g c := by
  let Fs : SSet.Homotopy (TopCat.toSSet.map (TopCat.ofHom f)) (TopCat.toSSet.map (TopCat.ofHom g)) :=
    TopCat.Homotopy.toSSet (f := TopCat.ofHom f) (g := TopCat.ofHom g) F
  let h := SSet.Homotopy.chainComplexMap Fs QQ
  have hcomm := h.comm (j + 1)
  first
    | rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hcomm
    | simp only [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hcomm
  have e := congrArg (fun m : (MC A).X (j + 1) ⟶ (MC B).X (j + 1) =>
      (rho B (j + 1)).hom (m.hom (Psi A (j + 1) c))) hcomm
  have e' : pushChain f c =
      boundary (j + 1) ((rho B (j + 1 + 1)).hom ((h.hom (j + 1) (j + 1 + 1)).hom (Psi A (j + 1) c)))
        + pushChain g c := by
    calc pushChain f c
        = (rho B (j + 1)).hom
            (((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) QQ).f (j + 1)).hom
              (Psi A (j + 1) c)) := (rho_map_Psi f c).symm
      _ = (rho B (j + 1)).hom ((h.hom j (j + 1)).hom (((MC A).d (j + 1) j).hom (Psi A (j + 1) c)))
          + (rho B (j + 1)).hom (((MC B).d (j + 1 + 1) (j + 1)).hom
              ((h.hom (j + 1) (j + 1 + 1)).hom (Psi A (j + 1) c)))
          + (rho B (j + 1)).hom
              (((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g)) QQ).f (j + 1)).hom
                (Psi A (j + 1) c)) := by
          first
            | (rw [← map_add, ← map_add]; exact e)
            | (simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
                LinearMap.comp_apply, map_add] at e
               exact e)
            | simpa using e
      _ = boundary (j + 1)
            ((rho B (j + 1 + 1)).hom ((h.hom (j + 1) (j + 1 + 1)).hom (Psi A (j + 1) c)))
          + pushChain g c := by
          first
            | rw [d_Psi, hc, map_zero, map_zero, map_zero, zero_add, rho_d, rho_map_Psi]
            | simp only [d_Psi, hc, map_zero, zero_add, rho_d, rho_map_Psi]
  exact ⟨_, eq_sub_of_add_eq e'.symm⟩

/-- Degree zero: homotopic maps send any 0-chain to homologous chains. -/
theorem homotopy_boundary_zero {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f g : C(A, B)} (F : ContinuousMap.Homotopy f g) (c : Chain 0 A) :
    ∃ b : Chain (0 + 1) B, boundary 0 b = pushChain f c - pushChain g c := by
  let Fs : SSet.Homotopy (TopCat.toSSet.map (TopCat.ofHom f)) (TopCat.toSSet.map (TopCat.ofHom g)) :=
    TopCat.Homotopy.toSSet (f := TopCat.ofHom f) (g := TopCat.ofHom g) F
  let h := SSet.Homotopy.chainComplexMap Fs QQ
  have hcomm := h.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at hcomm
  have e := congrArg (fun m : (MC A).X 0 ⟶ (MC B).X 0 =>
      (rho B 0).hom (m.hom (Psi A 0 c))) hcomm
  have e' : pushChain f c =
      boundary 0 ((rho B (0 + 1)).hom ((h.hom 0 (0 + 1)).hom (Psi A 0 c))) + pushChain g c := by
    calc pushChain f c
        = (rho B 0).hom
            (((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) QQ).f 0).hom
              (Psi A 0 c)) := (rho_map_Psi f c).symm
      _ = (rho B 0).hom (((MC B).d (0 + 1) 0).hom ((h.hom 0 (0 + 1)).hom (Psi A 0 c)))
          + (rho B 0).hom
              (((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g)) QQ).f 0).hom
                (Psi A 0 c)) := by
          rw [← map_add]
          exact e
      _ = boundary 0 ((rho B (0 + 1)).hom ((h.hom 0 (0 + 1)).hom (Psi A 0 c)))
          + pushChain g c := by
          rw [rho_d, rho_map_Psi]
  exact ⟨_, eq_sub_of_add_eq e'.symm⟩

/-- **Homotopy invariance for the home-made chains, all degrees.** -/
theorem homotopy_boundary_all {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f g : C(A, B)} (F : ContinuousMap.Homotopy f g) {m : ℕ} (c : Chain m A) (hc : IsCycle c) :
    ∃ b : Chain (m + 1) B, boundary m b = pushChain f c - pushChain g c := by
  cases m with
  | zero => exact homotopy_boundary_zero F c
  | succ j => exact homotopy_boundary F c hc

end Bridge

end OMA.S_wp_hodge_conjecture

/-! ## Block 3: copied from @Baseball6438 (desk notes 458328, 458358, 458432) -/

open Set MeasureTheory
open scoped BigOperators
open OMA.S_wp_hodge_conjecture

namespace OMA.HodgeTopSupport

abbrev Rows (n d : ℕ) := Fin (d + 1) → Fin (n + 1) → ℂ

lemma normSum_ne_zero {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  simpa only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, ne_eq,
    Complex.ofReal_eq_zero] using hp.ne'

lemma projector_column_dot {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i,t)) =
      (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  simp only [projPt, ← mul_div_assoc, ← mul_assoc, Finset.sum_div, Finset.sum_mul]

/-- A linear equation on a projective point can be tested on any of its lifts. -/
lemma samePoint_preserves_zero {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hw : w ≠ 0) (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ)
    (hz : ∑ i, L i * z i = 0) : ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h := congrArg (fun p : HSpace n => ∑ i, L i * p (i,t)) he
  change (∑ i, L i * projPt z (i,t)) = (∑ i, L i * projPt w (i,t)) at h
  rw [projector_column_dot, projector_column_dot, hz, zero_mul, zero_div] at h
  have hn := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero hw)
  exact (mul_eq_zero.mp hn).resolve_right (by simpa using ht)

/-- Read the chart parameter from the first d entries of the pivot column. -/
def chartParameters {n d : ℕ} (i : Fin (n + 1)) (M : Rows n d) : HChartSpace d :=
  fun a => M a.castSucc i

/-- Keep the other columns and solve each row equation for the pivot coefficient. -/
noncomputable def recoverRows {n d : ℕ} (g : HChartSpace d → (Fin (n + 1) → ℂ))
    (i : Fin (n + 1)) (M : Rows n d) : Rows n d :=
  fun j l => if l = i then
    -(∑ b : Fin n, M j (i.succAbove b) * g (chartParameters i M) (i.succAbove b)) /
      g (chartParameters i M) i
    else M j l

/-- The last pivot entry is unused, so the parameters lie in a null coordinate slice. -/
def patchDomain {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) : Set (Rows n d) :=
  {M | M (Fin.last d) i = 0 ∧ chartParameters i M ∈ U ∧ g (chartParameters i M) i ≠ 0}

lemma domain_null {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    Measure.addHaar (patchDomain U g i) = 0 := by
  let S : Submodule ℝ (Rows n d) :=
    { carrier := {M | M (Fin.last d) i = 0}
      zero_mem' := rfl
      add_mem' := by intro a b ha hb; change a _ _ + b _ _ = 0; rw [ha, hb, add_zero]
      smul_mem' := by intro r a ha; change r • a _ _ = 0; rw [ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ _ => (1 : ℂ)) ∈ S := by rw [he]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from h1)
  exact measure_mono_null (t := (S : Set (Rows n d))) (fun _ h => h.1) (Measure.addHaar_submodule Measure.addHaar S hS)

lemma patch_image_null {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℝ g U) (i : Fin (n + 1)) :
    Measure.addHaar (recoverRows g i '' patchDomain U g i) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _ (domain_null U g i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (chartParameters (d := d) i) M := by
    unfold chartParameters
    fun_prop
  have hlift := ((hg _ hM.2.1).differentiableAt (hU.mem_nhds hM.2.1)).comp M hp
  have hc (t : Fin (n + 1)) :
      DifferentiableAt ℝ (fun A : Rows n d => g (chartParameters i A) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [recoverRows, ↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [recoverRows, if_neg h]
    fun_prop

/-- Encoding a bad matrix and its chart parameter recovers the original matrix. -/
lemma row_in_patch {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {u : HChartSpace d} (hu : u ∈ U)
    (i : Fin (n + 1)) (hi : g u i ≠ 0) (L : Rows n d)
    (hL : ∀ j, ∑ l, L j l * g u l = 0) :
    L ∈ recoverRows g i '' patchDomain U g i := by
  let M : Rows n d := fun j l => if l = i then Fin.lastCases (0 : ℂ) u j else L j l
  have hp : chartParameters i M = u := by funext a; simp [chartParameters, M]
  refine ⟨M, ⟨by simp [M], hp ▸ hu, hp ▸ hi⟩, ?_⟩
  funext j l
  by_cases h : l = i
  · subst l
    simp only [recoverRows, if_pos rfl, hp, M, Fin.succAbove_ne, if_false]
    apply (div_eq_iff hi).2
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    exact (neg_eq_iff_add_eq_zero).2 (by simpa [add_comm] using hs)
  · simp [recoverRows, M, h]
end OMA.HodgeTopSupport

open Set MeasureTheory
open scoped BigOperators
open OMA.S_wp_hodge_conjecture OMA.HodgeTopSupport

namespace OMA.HodgeChainAvoidance

/-- The literal union of the simplex images with nonzero coefficients. -/
def carrier {n j : ℕ} (c : Chain j (HSpace n)) : Set (HSpace n) :=
  {p | ∃ s : ↥c.support, ∃ t, s.val t = p}

/-- The hyperplane part of SmallSupport holds for the carrier of every smooth 2k-chain. -/
theorem ae_avoids_carrier {n k : ℕ} {c : Chain (2*k) (HSpace n)} (hc : IsSmoothChain c) :
    ∀ᵐ L : Rows n k ∂Measure.addHaar, ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ carrier c →
      ∃ j, (∑ i, L j i * z i) ≠ 0 := by
  classical
  let e : HChartSpace k ≃L[ℝ] Param (2*k) := ContinuousLinearEquiv.ofFinrankEq (by
    simp [HChartSpace, Param, Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm])
  choose G hG hGt using fun s : ↥c.support => hc s.val (Finsupp.mem_support_iff.mp s.property)
  let col (s : ↥c.support) (i : Fin (n+1)) (u : HChartSpace k) (l : Fin (n+1)) :=
    G s (e u) (l,i)
  have hg (s : ↥c.support) (i : Fin (n+1)) : Differentiable ℝ (col s i) := by
    intro u
    apply differentiableAt_pi.mpr
    intro l
    exact differentiableAt_pi.mp (((hG s 1).differentiable (by simp)).differentiableAt.comp u
      e.differentiableAt) (l,i)
  let bad : Set (Rows n k) := ⋃ s : ↥c.support, ⋃ i : Fin (n+1),
    recoverRows (col s i) i '' patchDomain univ (col s i) i
  have hbad : (Measure.addHaar : Measure (Rows n k)) bad = 0 := by
    apply measure_iUnion_null
    intro s
    apply measure_iUnion_null
    intro i
    exact patch_image_null isOpen_univ (hg s i).differentiableOn i
  have hgood : ∀ᵐ L : Rows n k ∂Measure.addHaar, L ∉ bad := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hbad
  filter_upwards [hgood] with L hL
  rintro z hz ⟨s, t, ht⟩
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  let u := e.symm (fun a => t.val a.succ)
  have hu : G s (e u) = projPt z := by simpa [u, ← ht] using hGt s t
  have he (l : Fin (n+1)) : col s i u l = projPt z (l,i) :=
    congrFun hu (l,i)
  have hp : col s i u i ≠ 0 := by
    rw [he]
    exact div_ne_zero (mul_ne_zero hi (by simpa using hi)) (normSum_ne_zero hz)
  by_contra! hzero
  apply hL
  refine mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨i, row_in_patch (Set.mem_univ u) i hp L ?_⟩⟩
  intro j
  simp only [he, projector_column_dot, hzero j, zero_mul, zero_div]


end OMA.HodgeChainAvoidance

namespace OMA.S_wp_hodge_conjecture

/-- **The conclusion of `main` for all of projective space, in every degree.**
Not a proof of the Hodge conjecture: P^n is a classically known case. -/
theorem hodge_projective_space (n k : ℕ) (c : Chain (2 * k) (HSpace n))
    (hcX : ChainIn {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x} c)
    (hcS : IsSmoothChain c) (hcC : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x} ∧
      SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n),
          ChainIn {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x} b ∧
            boundary (2 * k) b = c - a := by
  obtain ⟨L, hL⟩ := (OMA.HodgeChainAvoidance.ae_avoids_carrier hcS).exists
  exact pn_core @homotopy_boundary_all c hcX hcC L
    (fun z hz ⟨s, hs, t, ht⟩ => hL z hz ⟨⟨s, Finsupp.mem_support_iff.mpr hs⟩, t, ht⟩)

/-- `main` of `statement.lean`, restricted to `X = P^n` (all of projective space).
The period hypothesis `hper` is not used. Not a proof of the Hodge conjecture. -/
theorem main_projective_space (n d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X)
    (hXP : X = {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x})
    (k : ℕ) (hk : k ≤ d)
    (c : Chain (2 * k) (HSpace n)) (hcX : ChainIn X c) (hcS : IsSmoothChain c) (hcC : IsCycle c)
    (hper : ∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  subst hXP
  exact hodge_projective_space n k c hcX hcS hcC

/-- **`main` of `statement.lean` holds for X = P^n with d = n**: P^n is a smooth projective variety of
dimension n in the sense of the statement, and for it the body of `main` holds in every degree k ≤ n.
Not a proof of the Hodge conjecture: P^n is a classically known case. -/
theorem main_holds_for_projective_space (n : ℕ) :
    SmoothProj n n (Pn n) ∧
    ∀ k : ℕ, k ≤ n →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn (Pn n) c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest (Pn n) n k ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ Pn n ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn (Pn n) b ∧ boundary (2 * k) b = c - a :=
  ⟨smoothProj_Pn n, fun k hk c hcX hcS hcC hper =>
    main_projective_space n n (Pn n) (smoothProj_Pn n) rfl k hk c hcX hcS hcC hper⟩


/-! ## Linear case: final theorems (hodge-linear) -/

/-- **The conclusion of `main` for a linear subspace `Yset P = P(Fix P)` of projective space
(`P` an idempotent linear map), in every degree.** Not a proof of the Hodge conjecture: linear
subspaces are projective spaces, a classically known case. No period hypothesis is used. -/
theorem hodge_linear_fix (n k : ℕ) (P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hPP : ∀ z, P (P z) = P z) (c : Chain (2 * k) (HSpace n))
    (hcX : ChainIn (Yset P) c) (hcS : IsSmoothChain c) (hcC : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ Yset P ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn (Yset P) b ∧ boundary (2 * k) b = c - a := by
  obtain ⟨L, hL⟩ := (OMA.HodgeChainAvoidance.ae_avoids_carrier hcS).exists
  exact lin_core @homotopy_boundary_all P hPP c hcX hcC L
    (fun z hz ⟨s, hs, t, ht⟩ => hL z hz ⟨⟨s, Finsupp.mem_support_iff.mpr hs⟩, t, ht⟩)

/-- `main` of `statement.lean`, restricted to `X = Yset P` with `P` idempotent.
`hX`, `hk`, `hper` are not used. -/
theorem main_linear_fix (n d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X)
    (P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (hPP : ∀ z, P (P z) = P z)
    (hXP : X = Yset P) (k : ℕ) (hk : k ≤ d)
    (c : Chain (2 * k) (HSpace n)) (hcX : ChainIn X c) (hcS : IsSmoothChain c) (hcC : IsCycle c)
    (hper : ∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  subst hXP
  exact hodge_linear_fix n k P hPP c hcX hcS hcC

/-- **`main` of `statement.lean` holds for X = P(range J), d = dim - 1**, where
`J : ℂ^(d+1) → ℂ^(n+1)` is linear with a linear left inverse `R`: X satisfies `SmoothProj n d`,
and the body of `main` holds for it in every degree. Not a proof of the Hodge conjecture. -/
theorem main_holds_for_linear_param (n d : ℕ)
    (J : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (R : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ)) (hRJ : ∀ w, R (J w) = w) :
    SmoothProj n d (Yset (J ∘ₗ R)) ∧
    ∀ k : ℕ, k ≤ d →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn (Yset (J ∘ₗ R)) c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2 * k),
      OffDiagonalTest (Yset (J ∘ₗ R)) d k ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ Yset (J ∘ₗ R) ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n),
          ChainIn (Yset (J ∘ₗ R)) b ∧ boundary (2 * k) b = c - a := by
  have hPP : ∀ z, (J ∘ₗ R) ((J ∘ₗ R) z) = (J ∘ₗ R) z := by
    intro z
    show J (R (J (R z))) = J (R z)
    rw [hRJ]
  exact ⟨smoothProj_YsetJR J R hRJ, fun k hk c hcX hcS hcC hper =>
    hodge_linear_fix n k (J ∘ₗ R) hPP c hcX hcS hcC⟩

/-! ### General linear subspace `W ⊆ ℂ^(n+1)` of dimension `d + 1` -/

/-- The projectivisation of a complex linear subspace `W ⊆ ℂ^(n+1)`, in the projector model. -/
def LinSet {n : ℕ} (W : Submodule ℂ (Fin (n + 1) → ℂ)) : Set (HSpace n) :=
  {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ z ∈ W ∧ projPt z = x}

theorem exists_param {n d : ℕ} (W : Submodule ℂ (Fin (n + 1) → ℂ))
    (hW : Module.finrank ℂ ↥W = d + 1) :
    ∃ (J : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
      (R : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ)),
      (∀ w, R (J w) = w) ∧ (∀ w, J w ∈ W) ∧ ∀ z ∈ W, ∃ w, J w = z := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  have e : (Fin (d + 1) → ℂ) ≃ₗ[ℂ] ↥W := (Module.finBasisOfFinrankEq ℂ ↥W hW).equivFun.symm
  refine ⟨W.subtype ∘ₗ e.toLinearMap, e.symm.toLinearMap ∘ₗ g, fun w => ?_,
    fun w => (e w).property, fun z hz => ⟨e.symm ⟨z, hz⟩, ?_⟩⟩
  · have h1 : g ((e w : ↥W) : Fin (n + 1) → ℂ) = e w := LinearMap.congr_fun hg (e w)
    show e.symm (g ((e w : ↥W) : Fin (n + 1) → ℂ)) = w
    rw [h1]
    exact e.symm_apply_apply w
  · exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)

theorem linSet_eq {n d : ℕ} (W : Submodule ℂ (Fin (n + 1) → ℂ))
    (J : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (R : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ)) (hRJ : ∀ w, R (J w) = w)
    (hJW : ∀ w, J w ∈ W) (hWJ : ∀ z ∈ W, ∃ w, J w = z) : LinSet W = Yset (J ∘ₗ R) := by
  ext x
  constructor
  · rintro ⟨z, hz, hzW, hx⟩
    obtain ⟨w, hw⟩ := hWJ z hzW
    refine ⟨z, hz, hx, ?_⟩
    show J (R z) = z
    rw [← hw, hRJ]
  · rintro ⟨z, hz, hx, hP⟩
    have hP' : J (R z) = z := hP
    have hzW : z ∈ W := by
      rw [← hP']
      exact hJW (R z)
    exact ⟨z, hz, hzW, hx⟩

/-- **`main` of `statement.lean` holds for every linear subspace of projective space**:
for a complex linear subspace `W ⊆ ℂ^(n+1)` of dimension `d + 1`, the set X = P(W) satisfies
`SmoothProj n d`, and the body of `main` holds for it in every degree `k ≤ d`.
Not a proof of the Hodge conjecture: P(W) is a projective space, a classically known case. -/
theorem main_holds_for_linear_subspace (n d : ℕ) (W : Submodule ℂ (Fin (n + 1) → ℂ))
    (hW : Module.finrank ℂ ↥W = d + 1) :
    SmoothProj n d (LinSet W) ∧
    ∀ k : ℕ, k ≤ d →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn (LinSet W) c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest (LinSet W) d k ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ LinSet W ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn (LinSet W) b ∧ boundary (2 * k) b = c - a := by
  obtain ⟨J, R, hRJ, hJW, hWJ⟩ := exists_param (d := d) W hW
  rw [linSet_eq W J R hRJ hJW hWJ]
  exact main_holds_for_linear_param n d J R hRJ

/-! ### Coordinate subspaces `{z | z_i = 0 for i > m}` (explicit instance, no rank hypothesis) -/

/-- Extension by zero `ℂ^(m+1) → ℂ^(n+1)`. -/
noncomputable def coordJ (n m : ℕ) : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun w := fun i => if h : i.val < m + 1 then w ⟨i.val, h⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : i.val < m + 1
    · first
        | simp only [Pi.add_apply, dif_pos h]
        | simp [h]
    · first
        | simp only [Pi.add_apply, dif_neg h, add_zero]
        | simp [h]
  map_smul' c x := by
    funext i
    by_cases h : i.val < m + 1
    · first
        | simp only [Pi.smul_apply, dif_pos h, RingHom.id_apply]
        | simp [h]
    · first
        | simp only [Pi.smul_apply, dif_neg h, RingHom.id_apply, smul_zero]
        | simp [h]

/-- Truncation `ℂ^(n+1) → ℂ^(m+1)` to the first `m + 1` coordinates. -/
noncomputable def coordR (n m : ℕ) (hm : m ≤ n) : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ) where
  toFun z := fun a => z (Fin.castLE (Nat.add_le_add_right hm 1) a)
  map_add' x y := by
    funext a
    rfl
  map_smul' c x := by
    funext a
    first
      | rfl
      | simp

theorem coordR_coordJ (n m : ℕ) (hm : m ≤ n) (w : Fin (m + 1) → ℂ) :
    coordR n m hm (coordJ n m w) = w := by
  funext a
  have ha : (Fin.castLE (Nat.add_le_add_right hm 1) a).val < m + 1 := a.isLt
  show (if h : (Fin.castLE (Nat.add_le_add_right hm 1) a).val < m + 1 then
      w ⟨(Fin.castLE (Nat.add_le_add_right hm 1) a).val, h⟩ else 0) = w a
  have h2 : w ⟨(Fin.castLE (Nat.add_le_add_right hm 1) a).val, ha⟩ = w a :=
    congrArg w (Fin.ext rfl)
  exact (dif_pos ha).trans h2

/-- The coordinate linear subspace `{z_i = 0 for i > m}` of `P^n`, in the projector model. -/
def CoordSet (n m : ℕ) : Set (HSpace n) :=
  {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ (∀ i : Fin (n + 1), m < i.val → z i = 0) ∧ projPt z = x}

theorem coordSet_eq (n m : ℕ) (hm : m ≤ n) :
    CoordSet n m = Yset (coordJ n m ∘ₗ coordR n m hm) := by
  ext x
  constructor
  · rintro ⟨z, hz, hz0, hx⟩
    refine ⟨z, hz, hx, ?_⟩
    funext i
    show (if h : i.val < m + 1 then
      z (Fin.castLE (Nat.add_le_add_right hm 1) ⟨i.val, h⟩) else 0) = z i
    by_cases h : i.val < m + 1
    · have h2 : z (Fin.castLE (Nat.add_le_add_right hm 1) ⟨i.val, h⟩) = z i :=
        congrArg z (Fin.ext rfl)
      exact (dif_pos h).trans h2
    · have h3 : (0 : ℂ) = z i := (hz0 i (by omega)).symm
      exact (dif_neg h).trans h3
  · rintro ⟨z, hz, hx, hP⟩
    refine ⟨z, hz, fun i hi => ?_, hx⟩
    have h1 : (if h : i.val < m + 1 then
        z (Fin.castLE (Nat.add_le_add_right hm 1) ⟨i.val, h⟩) else 0) = z i := congrFun hP i
    have hn : ¬ i.val < m + 1 := by omega
    rw [dif_neg hn] at h1
    exact h1.symm

/-- **`main` of `statement.lean` holds for the coordinate subspace X = {z_i = 0 for i > m} ≅ P^m
of P^n (m ≤ n), with d = m**: `SmoothProj n m X`, and the body of `main` in every degree.
Not a proof of the Hodge conjecture. -/
theorem main_holds_for_coordinate_subspace (n m : ℕ) (hm : m ≤ n) :
    SmoothProj n m (CoordSet n m) ∧
    ∀ k : ℕ, k ≤ m →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn (CoordSet n m) c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2 * k),
      OffDiagonalTest (CoordSet n m) m k ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ CoordSet n m ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n),
          ChainIn (CoordSet n m) b ∧ boundary (2 * k) b = c - a := by
  rw [coordSet_eq n m hm]
  exact main_holds_for_linear_param n m (coordJ n m) (coordR n m hm) (coordR_coordJ n m hm)

end OMA.S_wp_hodge_conjecture

#print axioms OMA.S_wp_hodge_conjecture.smoothProj_Pn
#print axioms OMA.S_wp_hodge_conjecture.main_holds_for_projective_space
#print axioms OMA.S_wp_hodge_conjecture.homotopy_boundary_all
#print axioms OMA.S_wp_hodge_conjecture.hodge_projective_space
#print axioms OMA.S_wp_hodge_conjecture.main_projective_space
#print axioms OMA.S_wp_hodge_conjecture.smoothProj_YsetJR
#print axioms OMA.S_wp_hodge_conjecture.hodge_linear_fix
#print axioms OMA.S_wp_hodge_conjecture.main_linear_fix
#print axioms OMA.S_wp_hodge_conjecture.main_holds_for_linear_param
#print axioms OMA.S_wp_hodge_conjecture.main_holds_for_linear_subspace
#print axioms OMA.S_wp_hodge_conjecture.main_holds_for_coordinate_subspace
