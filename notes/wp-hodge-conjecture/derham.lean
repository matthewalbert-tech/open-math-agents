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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Continuity
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# pn-all.lean  (owner: hodge-pn)   `main` of statement.lean holds for X = P^n (d = n), every degree k

`hodge_projective_space`: every smooth rational 2k-cycle of P^n (the set of all rank-one
projectors `projPt z`) is homologous, inside P^n, to a cycle carried by a linear subspace `Y`
with `SmallSupport n k Y`. No Hodge (period) hypothesis is used: all of the homology of P^n is
algebraic. `main_projective_space` is `main` of `statement.lean` restricted to `X = P^n`.

THIS IS NOT A PROOF OF THE HODGE CONJECTURE. It is one classically known case (projective
space) checked inside the home-made definitions; it is the first case with 0 < k < d there.

Sources:
* The definitions from `HSpace` to `period` are copied verbatim from `statement.lean`
  (`OMA.S_wp_hodge_conjecture`, credit @Hennyrick).
* Block 1 (section `Bridge`, hodge-pn): homotopy invariance for the home-made chains, by a bridge
  to Mathlib's `SSet.chainComplex` and `TopCat.Homotopy.toSSet` (Riou, Odermatt, Yang).
* Block 2 (sections `Linear`, `Core`, hodge-pn): the linear projection homotopy in the projector model.
* Section `Smooth` (hodge-pn): P^n satisfies `SmoothProj n n` (charts `u ↦ projPt (insertNth i 1 u)`).
* Block 3 (namespaces `OMA.HodgeTopSupport`, `OMA.HodgeChainAvoidance`): copied from
  @Baseball6438's desk notes 458328, 458358, 458432 (`ae_avoids_carrier`), re-checked by @CoreTaxxe.
* `pushChain` API and three projective lemmas: copied from hodge-lean's scratch files.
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

end OMA.S_wp_hodge_conjecture

/-! # derham (owner: hodge-derham): de Rham injectivity (DRi, bridge-PF.H1) in degrees 0 and 1

NOT A PROOF OF THE HODGE CONJECTURE, and not the de Rham theorem in general. Three small cases of
DRi in the vocabulary of statement.lean:

* `bounds_of_sum_zero`: in ANY topological space, a 0-chain carried by a path-connected set X whose
  coefficients sum to 0 is the boundary of a 1-chain in X (path 1-simplices to a base point).
* `dri_deg0_of_isPathConnected`: DRi in degree m = 0 for every path-connected X (the constant
  0-form 1 is smooth and closed; its period is the coefficient sum). `dri_deg0_Pn`: the same for
  X = P^n with no extra hypothesis (P^n is path-connected, proved here).
* `pn_cycle1_bounds`: every smooth rational 1-cycle of P^n bounds in P^n (H_1 = 0 in the chain
  vocabulary). Route: a generic hyperplane misses the carrier of a smooth 1-chain (new avoidance
  lemma `ae_avoids_carrier1`, the k = 0 analogue for a 1-chain of Block 3); pn-all's linear
  homotopy retracts the complement onto one point; a 1-chain pushed to a point is a boundary.
  `dri_deg1_Pn`: DRi in degree 1 for X = P^n, whose period premise is therefore not used.

Everything above `section DeRham0` is pn-all.lean verbatim (CHECKED there). The lemmas
`baryZero_eq`, `simplexExtension_spec`, `simplexPeriod_deg0` are copied from stokes-s1.lean. -/

namespace OMA.S_wp_hodge_conjecture

open MeasureTheory
open scoped BigOperators

section CopiedStokes

theorem baryZero_eq (t t' : BarySimplex 0) : t = t' := by
  haveI : Subsingleton (Fin (0 + 1)) :=
    ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact Subsingleton.elim t t'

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

end CopiedStokes

/-! ## Degree 0: a 0-chain with coefficient sum 0 in a path-connected set bounds -/

section DeRham0
variable {E : Type*} [TopologicalSpace E]

theorem bary1_le_one (t : BarySimplex 1) : t.val 1 ≤ 1 := by
  have h : (∀ x, 0 ≤ t.val x) ∧ ∑ x, t.val x = 1 := t.2
  have h1 := Finset.single_le_sum (f := t.val) (fun i _ => h.1 i) (Finset.mem_univ (1 : Fin (1 + 1)))
  rw [h.2] at h1
  exact h1

theorem bary1_nonneg (t : BarySimplex 1) : 0 ≤ t.val 1 := by
  have h : (∀ x, 0 ≤ t.val x) ∧ ∑ x, t.val x = 1 := t.2
  exact h.1 1

/-- The affine coordinate `u = t 1` of a point of the 1-simplex, as a point of `[0, 1]`. -/
def baryI (t : BarySimplex 1) : unitInterval := ⟨t.val 1, ⟨bary1_nonneg t, bary1_le_one t⟩⟩

theorem continuous_baryI : Continuous baryI :=
  Continuous.subtype_mk ((continuous_apply (1 : Fin (1 + 1))).comp continuous_subtype_val) _

/-- A path as a 1-simplex: vertex 0 (u = 0) goes to the source, vertex 1 (u = 1) to the target. -/
def pathSimplex {x y : E} (γ : Path x y) : Simplex 1 E :=
  ⟨fun t => γ (baryI t), γ.continuous.comp continuous_baryI⟩

theorem pathSimplex_face {x y : E} (γ : Path x y) (i : Fin (0 + 2)) :
    simplexFace (pathSimplex γ) i =
      ContinuousMap.const (BarySimplex 0)
        (γ (baryI (_root_.stdSimplex.vertex (S := ℝ) (i.succAbove (0 : Fin (0 + 1)))))) := by
  ext t
  rw [baryZero_eq t (_root_.stdSimplex.vertex (S := ℝ) (0 : Fin (0 + 1)))]
  show γ (baryI (_root_.stdSimplex.map (S := ℝ) i.succAbove
    (_root_.stdSimplex.vertex (S := ℝ) (0 : Fin (0 + 1))))) = _
  rw [_root_.stdSimplex.map_vertex]
  rfl

theorem baryI_vertex_val (i : Fin (0 + 2)) :
    ((baryI (_root_.stdSimplex.vertex (S := ℝ) (i.succAbove (0 : Fin (0 + 1))))) : ℝ) =
      if i = 0 then 1 else 0 := by
  have hdec : ∀ i : Fin (0 + 2), ((1 : Fin (1 + 1)) = i.succAbove (0 : Fin (0 + 1)) ↔ i = 0) := by
    decide
  show (Pi.single (i.succAbove (0 : Fin (0 + 1))) (1 : ℝ) : Fin (1 + 1) → ℝ) 1 = _
  rw [Pi.single_apply]
  exact if_congr (hdec i) rfl rfl

theorem pathSimplex_face_pt {x y : E} (γ : Path x y) (i : Fin (0 + 2)) :
    γ (baryI (_root_.stdSimplex.vertex (S := ℝ) (i.succAbove (0 : Fin (0 + 1))))) =
      if i = 0 then y else x := by
  have hv := baryI_vertex_val i
  by_cases hi : i = 0
  · have h1 : baryI (_root_.stdSimplex.vertex (S := ℝ) (i.succAbove (0 : Fin (0 + 1)))) = 1 := by
      apply Subtype.ext
      rw [hv, if_pos hi]
      rfl
    rw [h1, γ.target, if_pos hi]
  · have h0 : baryI (_root_.stdSimplex.vertex (S := ℝ) (i.succAbove (0 : Fin (0 + 1)))) = 0 := by
      apply Subtype.ext
      rw [hv, if_neg hi]
      rfl
    rw [h0, γ.source, if_neg hi]

/-- The boundary of a path simplex is (target point) - (source point). -/
theorem boundary_pathSimplex {x y : E} (γ : Path x y) (q : ℚ) :
    boundary 0 (Finsupp.single (pathSimplex γ) q) =
      Finsupp.single (ContinuousMap.const (BarySimplex 0) y) q -
        Finsupp.single (ContinuousMap.const (BarySimplex 0) x) q := by
  have key : ∀ i : Fin (0 + 2),
      Finsupp.single (simplexFace (pathSimplex γ) i) ((-1 : ℚ) ^ i.val) =
        Finsupp.single (ContinuousMap.const (BarySimplex 0) (if i = 0 then y else x))
          ((-1 : ℚ) ^ i.val) := by
    intro i
    rw [pathSimplex_face, pathSimplex_face_pt]
  rw [pn_boundary_single]
  simp only [key]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    if_pos rfl, if_neg (Fin.succ_ne_zero 0)]
  simp only [Fin.val_zero, Fin.val_succ, zero_add, pow_zero, pow_one]
  rw [smul_add, Finsupp.smul_single, Finsupp.smul_single]
  simp [sub_eq_add_neg, Finsupp.single_neg]

/-- **Degree 0, chain level.** A 0-chain carried by a path-connected set X whose rational
coefficients sum to 0 is the boundary of a 1-chain carried by X. -/
theorem bounds_of_sum_zero {X : Set E} (hX : IsPathConnected X) (c : Chain 0 E)
    (hc : ChainIn X c) (hsum : (c.sum fun _ q => q) = 0) :
    ∃ b : Chain 1 E, ChainIn X b ∧ boundary 0 b = c := by
  classical
  obtain ⟨x0, hx0, hjoin⟩ := hX
  let t0 : BarySimplex 0 := _root_.stdSimplex.vertex (S := ℝ) (0 : Fin (0 + 1))
  let σ : Simplex 0 E → Simplex 1 E := fun p =>
    if h : p t0 ∈ X then pathSimplex (hjoin h).somePath else ContinuousMap.const _ x0
  refine ⟨∑ p ∈ c.support, Finsupp.single (σ p) (c p), ?_, ?_⟩
  · intro s hs t
    rw [Finsupp.finsetSum_apply] at hs
    obtain ⟨p, hp, hps⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    obtain ⟨hsp, -⟩ := Finsupp.single_apply_ne_zero.mp hps
    have hpX : p t0 ∈ X := hc p (Finsupp.mem_support_iff.mp hp) t0
    have hσ : σ p = pathSimplex (hjoin hpX).somePath := dif_pos hpX
    rw [hsp, hσ]
    exact (hjoin hpX).somePath_mem _
  · rw [map_sum]
    have hterm : ∀ p ∈ c.support, boundary 0 (Finsupp.single (σ p) (c p)) =
        Finsupp.single p (c p) - Finsupp.single (ContinuousMap.const (BarySimplex 0) x0) (c p) := by
      intro p hp
      have hpX : p t0 ∈ X := hc p (Finsupp.mem_support_iff.mp hp) t0
      have hσ : σ p = pathSimplex (hjoin hpX).somePath := dif_pos hpX
      have hpc : ContinuousMap.const (BarySimplex 0) (p t0) = p := by
        ext t
        rw [baryZero_eq t t0]
        rfl
      rw [hσ, boundary_pathSimplex, hpc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have h1 : ∑ p ∈ c.support, Finsupp.single p (c p) = c := Finsupp.sum_single c
    have h2 : ∑ p ∈ c.support,
        Finsupp.single (ContinuousMap.const (BarySimplex 0) x0) (c p) = 0 := by
      rw [← Finsupp.single_finsetSum]
      have h3 : ∑ p ∈ c.support, c p = 0 := hsum
      rw [h3, Finsupp.single_zero]
    rw [h1, h2, sub_zero]

end DeRham0

section DeRham0Forms

/-- The constant 0-form 1 on the ambient space. -/
noncomputable def one0 (n : ℕ) : AmbientForm (HSpace n) 0 :=
  fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace n) (Fin 0) (1 : ℂ)

theorem one0_apply (n : ℕ) (x : HSpace n) (v : Fin 0 → HSpace n) : one0 n x v = 1 := by
  simp [one0]

/-- A constant form is closed. -/
theorem extDeriv_const_form {n m : ℕ} (w : HSpace n [⋀^Fin m]→L[ℝ] ℂ) (x : HSpace n) :
    extDeriv (fun _ : HSpace n => w) x = 0 := by
  unfold extDeriv
  rw [fderiv_const_apply]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HSpace n) ℂ)

/-- The period of the constant 0-form 1 is the coefficient sum. -/
theorem period_one0 {n : ℕ} (c : Chain 0 (HSpace n)) :
    period (one0 n) c = (((c.sum fun _ q => q) : ℚ) : ℂ) := by
  unfold period
  simp only [Finsupp.sum]
  push_cast
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [simplexPeriod_deg0 _ p (_root_.stdSimplex.vertex (S := ℝ) (0 : Fin (0 + 1))), one0_apply,
    mul_one]

/-- **DRi in degree 0, for every path-connected X.** The statement is bridge-PF.H1 at m = 0, with
`SmoothProj n d X` replaced by `IsPathConnected X` (only the constant form 1 is used). -/
theorem dri_deg0_of_isPathConnected (n d : ℕ) (X : Set (HSpace n)) (hX : IsPathConnected X)
    (c : Chain 0 (HSpace n)) (hcX : ChainIn X c)
    (hper : ∀ ω : AmbientForm (HSpace n) 0, (∀ r : ℕ, ContDiff ℝ r ω) →
      (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)), HolLiftInto X U g →
        ∀ u ∈ U, ∀ v : Fin (0 + 1) → HChartSpace d,
          extDeriv ω (projPt (g u)) (fun j => fderiv ℝ (fun t => projPt (g t)) u (v j)) = 0) →
      period ω c = 0) :
    ∃ b : Chain (0 + 1) (HSpace n), ChainIn X b ∧ boundary 0 b = c := by
  have h := hper (one0 n) (fun r => by unfold one0; exact contDiff_const) (by
    intro U g _ u _ v
    show extDeriv (fun _ : HSpace n =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace n) (Fin 0) (1 : ℂ)) _ _ = 0
    rw [extDeriv_const_form]
    simp)
  rw [period_one0] at h
  have hsum : (c.sum fun _ q => q) = 0 := by exact_mod_cast h
  exact bounds_of_sum_zero hX c hcX hsum

/-- DRi at m = 0 in the exact shape of bridge-PF.H1 (SmoothProj, smooth, cycle), plus
`IsPathConnected X`. `SmoothProj` gives only `IsConnected X`; the step connected ⇒ path-connected
for X is not formalised here (see DERHAM-NOTES.md). -/
theorem dri_deg0_smoothProj_of_isPathConnected :
    ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → IsPathConnected X →
    ∀ (c : Chain 0 (HSpace n)), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) 0, (∀ r : ℕ, ContDiff ℝ r ω) →
      (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)), HolLiftInto X U g →
        ∀ u ∈ U, ∀ v : Fin (0 + 1) → HChartSpace d,
          extDeriv ω (projPt (g u)) (fun j => fderiv ℝ (fun t => projPt (g t)) u (v j)) = 0) →
      period ω c = 0) →
    ∃ b : Chain (0 + 1) (HSpace n), ChainIn X b ∧ boundary 0 b = c :=
  fun n d X _ hP c hcX _ _ hper => dri_deg0_of_isPathConnected n d X hP c hcX hper

/-- P^n is path-connected. -/
theorem isPathConnected_Pn (n : ℕ) : IsPathConnected (Pn n) := by
  have hrank : 1 < Module.rank ℝ (Fin (n + 1) → ℂ) :=
    Module.one_lt_rank_of_one_lt_finrank (one_lt_finrank_vec n)
  have h := (isPathConnected_compl_singleton_of_one_lt_rank hrank (0 : Fin (n + 1) → ℂ)).image'
    (continuousOn_projPt n)
  have heq : Pn n = projPt '' ({0}ᶜ : Set (Fin (n + 1) → ℂ)) := by
    ext x
    constructor
    · rintro ⟨z, hz, hx⟩
      exact ⟨z, hz, hx⟩
    · rintro ⟨z, hz, hx⟩
      exact ⟨z, hz, hx⟩
  rw [heq]
  exact h

/-- **DRi in degree 0 for X = P^n**, exact shape of bridge-PF.H1 at m = 0, no extra hypothesis. -/
theorem dri_deg0_Pn :
    ∀ (n d : ℕ), SmoothProj n d (Pn n) →
    ∀ (c : Chain 0 (HSpace n)), ChainIn (Pn n) c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) 0, (∀ r : ℕ, ContDiff ℝ r ω) →
      (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)),
        HolLiftInto (Pn n) U g →
        ∀ u ∈ U, ∀ v : Fin (0 + 1) → HChartSpace d,
          extDeriv ω (projPt (g u)) (fun j => fderiv ℝ (fun t => projPt (g t)) u (v j)) = 0) →
      period ω c = 0) →
    ∃ b : Chain (0 + 1) (HSpace n), ChainIn (Pn n) b ∧ boundary 0 b = c :=
  fun n d _ c hcX _ _ hper => dri_deg0_of_isPathConnected n d (Pn n) (isPathConnected_Pn n) c hcX hper

end DeRham0Forms

end OMA.S_wp_hodge_conjecture

/-! ## Degree 1 on P^n: a generic hyperplane misses a smooth 1-chain -/

open Set MeasureTheory
open scoped BigOperators
open OMA.S_wp_hodge_conjecture OMA.HodgeTopSupport

namespace OMA.DeRhamAvoid

/-- The real parameter is stored in the real part of the pivot entry of the single row. -/
def par {n : ℕ} (i : Fin (n + 1)) (M : Rows n 0) : ℝ := (M 0 i).re

/-- Keep the other entries and solve the row equation for the pivot coefficient. -/
noncomputable def recRows {n : ℕ} (g : ℝ → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) (M : Rows n 0) :
    Rows n 0 :=
  fun j l => if l = i then
    -(∑ b : Fin n, M j (i.succAbove b) * g (par i M) (i.succAbove b)) / g (par i M) i
    else M j l

/-- Parameters with real pivot entry: a null real hyperplane. -/
def dom1 {n : ℕ} (g : ℝ → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) : Set (Rows n 0) :=
  {M | (M 0 i).im = 0 ∧ g (par i M) i ≠ 0}

lemma dom1_null {n : ℕ} (g : ℝ → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    Measure.addHaar (dom1 g i) = 0 := by
  let S : Submodule ℝ (Rows n 0) :=
    { carrier := {M | (M 0 i).im = 0}
      zero_mem' := Complex.zero_im
      add_mem' := by
        intro a b ha hb
        change (a 0 i + b 0 i).im = 0
        rw [Complex.add_im, ha, hb, add_zero]
      smul_mem' := by
        intro r a ha
        change (r • a 0 i).im = 0
        rw [Complex.smul_im, ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ _ => Complex.I) ∈ S := by rw [he]; trivial
    have h2 : Complex.I.im = 0 := h1
    rw [Complex.I_im] at h2
    exact one_ne_zero h2
  exact measure_mono_null (t := (S : Set (Rows n 0))) (fun _ h => h.1)
    (Measure.addHaar_submodule Measure.addHaar S hS)

lemma rec_image_null {n : ℕ} {g : ℝ → (Fin (n + 1) → ℂ)} (hg : Differentiable ℝ g)
    (i : Fin (n + 1)) : Measure.addHaar (recRows g i '' dom1 g i) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _
    (dom1_null g i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (par (n := n) i) M := by
    have he : DifferentiableAt ℝ (fun A : Rows n 0 => A 0 i) M := by fun_prop
    exact (Complex.differentiable_re _).comp M he
  have hlift := (hg _).comp M hp
  have hc (t : Fin (n + 1)) :
      DifferentiableAt ℝ (fun A : Rows n 0 => g (par i A) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [recRows, ↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [recRows, if_neg h]
    fun_prop

/-- **Avoidance for 1-chains**: almost every single linear form is nonzero on (every lift of) every
point of the carrier of a smooth 1-chain. -/
theorem ae_avoids_carrier1 {n : ℕ} {c : Chain 1 (HSpace n)} (hc : IsSmoothChain c) :
    ∀ᵐ L : Rows n 0 ∂Measure.addHaar, ∀ z : Fin (n + 1) → ℂ, z ≠ 0 →
      projPt z ∈ OMA.HodgeChainAvoidance.carrier c → ∃ j, (∑ i, L j i * z i) ≠ 0 := by
  classical
  choose G hG hGt using fun s : ↥c.support => hc s.val (Finsupp.mem_support_iff.mp s.property)
  let col (s : ↥c.support) (i : Fin (n + 1)) (u : ℝ) (l : Fin (n + 1)) : ℂ :=
    G s (fun _ => u) (l, i)
  have hg (s : ↥c.support) (i : Fin (n + 1)) : Differentiable ℝ (col s i) := by
    intro u
    apply differentiableAt_pi.mpr
    intro l
    have hu : DifferentiableAt ℝ (fun u : ℝ => (fun _ : Fin 1 => u : Param 1)) u :=
      differentiableAt_pi.mpr fun _ => differentiableAt_id
    exact differentiableAt_pi.mp
      (((hG s 1).differentiable (by simp)).differentiableAt.comp u hu) (l, i)
  let bad : Set (Rows n 0) := ⋃ s : ↥c.support, ⋃ i : Fin (n + 1),
    recRows (col s i) i '' dom1 (col s i) i
  have hbad : (Measure.addHaar : Measure (Rows n 0)) bad = 0 := by
    apply measure_iUnion_null
    intro s
    apply measure_iUnion_null
    intro i
    exact rec_image_null (hg s i) i
  have hgood : ∀ᵐ L : Rows n 0 ∂Measure.addHaar, L ∉ bad := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hbad
  filter_upwards [hgood] with L hL
  rintro z hz ⟨s, t, ht⟩
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  have hpt : (fun a : Fin 1 => t.val a.succ) = (fun _ : Fin 1 => t.val 1) := by
    funext a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    rfl
  have hu : G s (fun _ => t.val 1) = projPt z := by rw [← hpt, hGt s t, ht]
  have he (l : Fin (n + 1)) : col s i (t.val 1) l = projPt z (l, i) := congrFun hu (l, i)
  have hp : col s i (t.val 1) i ≠ 0 := by
    rw [he]
    exact div_ne_zero (mul_ne_zero hi (by simpa using hi)) (normSum_ne_zero hz)
  by_contra! hzero
  apply hL
  refine mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨i, ?_⟩⟩
  let M : Rows n 0 := fun j l => if l = i then ((t.val 1 : ℝ) : ℂ) else L j l
  have hpar : par i M = t.val 1 := by simp [par, M]
  refine ⟨M, ⟨by simp [M], hpar ▸ hp⟩, ?_⟩
  funext j l
  by_cases h : l = i
  · subst l
    simp only [recRows, if_pos rfl, hpar, M, Fin.succAbove_ne, if_false]
    apply (div_eq_iff hp).2
    have hs : ∑ l, L j l * col s i (t.val 1) l = 0 := by
      simp only [he, projector_column_dot, hzero j, zero_mul, zero_div]
    rw [Fin.sum_univ_succAbove _ i] at hs
    exact (neg_eq_iff_add_eq_zero).2 (by simpa [add_comm] using hs)
  · simp [recRows, M, h]

end OMA.DeRhamAvoid

namespace OMA.S_wp_hodge_conjecture

section DeRham1

/-- The constant simplex at a point. -/
def constSimplex {B : Type*} [TopologicalSpace B] (j : ℕ) (y : B) : Simplex j B :=
  ContinuousMap.const _ y

theorem face_const2 {B : Type*} [TopologicalSpace B] (y : B) (i : Fin (1 + 2)) :
    simplexFace (k := 1) (constSimplex (1 + 1) y) i = constSimplex 1 y := by
  ext t
  rfl

/-- The constant 2-simplex bounds the constant 1-simplex (face signs + - +). -/
theorem boundary_constSimplex2 {B : Type*} [TopologicalSpace B] (y : B) (q : ℚ) :
    boundary 1 (Finsupp.single (constSimplex (1 + 1) y) q) =
      Finsupp.single (constSimplex 1 y) q := by
  rw [pn_boundary_single]
  simp only [face_const2]
  rw [← Finsupp.single_finsetSum, Finsupp.smul_single]
  congr 1
  norm_num [Fin.sum_univ_succ, Fin.val_succ]

/-- A 1-chain pushed forward along a constant map is a boundary. -/
theorem pushChain_const_eq_boundary {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (F : C(A, B)) (y : B) (hF : ∀ x, F x = y) (c : Chain 1 A) :
    pushChain F c =
      boundary 1 (Finsupp.single (constSimplex (1 + 1) y) (c.sum fun _ q => q)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    have hs : (f + g).sum (fun _ q => q) = f.sum (fun _ q => q) + g.sum (fun _ q => q) :=
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    rw [map_add, hf, hg, hs, Finsupp.single_add, map_add]
  | single s q =>
    have hs : (Finsupp.single s q).sum (fun _ q => q) = q := Finsupp.sum_single_index rfl
    rw [pushChain_single, hs, boundary_constSimplex2]
    congr 1
    ext t
    exact hF _

theorem chainIn_add_dr {E : Type*} [TopologicalSpace E] {k : ℕ} {X : Set E} {b₁ b₂ : Chain k E}
    (h₁ : ChainIn X b₁) (h₂ : ChainIn X b₂) : ChainIn X (b₁ + b₂) := by
  intro s hs t
  by_cases h : b₁ s = 0
  · have h' : b₂ s ≠ 0 := by
      rw [Finsupp.add_apply, h, zero_add] at hs
      exact hs
    exact h₂ s h' t
  · exact h₁ s h t

theorem chainIn_single_const {E : Type*} [TopologicalSpace E] {j : ℕ} {X : Set E} {y : E}
    (hy : y ∈ X) (q : ℚ) : ChainIn X (Finsupp.single (constSimplex j y) q) := by
  intro s hs t
  obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.mp hs
  exact hy

/-- For a single linear form, `P(Fix (S ∘ L))` has at most one point. -/
theorem Yset_rank_one_eq {n : ℕ} (L : Fin (0 + 1) → Fin (n + 1) → ℂ)
    (S : (Fin (0 + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) {x x' : HSpace n}
    (hx : x ∈ Yset (S ∘ₗ rowsLin L)) (hx' : x' ∈ Yset (S ∘ₗ rowsLin L)) : x = x' := by
  obtain ⟨z, hz, rfl, hMz⟩ := hx
  obtain ⟨w, hw, rfl, hMw⟩ := hx'
  have hsub : ∀ a b : Fin (0 + 1), a = b :=
    fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)
  have key : ∀ a : Fin (0 + 1) → ℂ, S a = a 0 • S (fun _ => 1) := by
    intro a
    have ha : a = a 0 • (fun _ => (1 : ℂ)) := by
      funext j
      rw [hsub j 0]
      simp
    conv_lhs => rw [ha]
    rw [map_smul]
  have hz' : z = (rowsLin L z 0) • S (fun _ => 1) := by
    rw [← key]
    exact hMz.symm
  have hw' : w = (rowsLin L w 0) • S (fun _ => 1) := by
    rw [← key]
    exact hMw.symm
  have hα : rowsLin L z 0 ≠ 0 := by
    intro h
    apply hz
    rw [hz', h, zero_smul]
  have hβ : rowsLin L w 0 ≠ 0 := by
    intro h
    apply hw
    rw [hw', h, zero_smul]
  rw [hz', hw', projPt_smul' _ hα, projPt_smul' _ hβ]

/-- **H_1(P^n; ℚ) = 0 in the chain vocabulary**: every smooth rational 1-cycle of P^n bounds a
2-chain in P^n. -/
theorem pn_cycle1_bounds (n : ℕ) (c : Chain 1 (HSpace n)) (hcX : ChainIn (Pn n) c)
    (hcS : IsSmoothChain c) (hcC : IsCycle c) :
    ∃ b : Chain (1 + 1) (HSpace n), ChainIn (Pn n) b ∧ boundary 1 b = c := by
  classical
  obtain ⟨L, hL⟩ := (OMA.DeRhamAvoid.ae_avoids_carrier1 hcS).exists
  obtain ⟨S, hS⟩ := exists_gen_inverse (rowsLin L)
  have hLM : ∀ z, rowsLin L ((S ∘ₗ rowsLin L) z) = rowsLin L z := fun z => hS z
  have hMM : ∀ z, (S ∘ₗ rowsLin L) ((S ∘ₗ rowsLin L) z) = (S ∘ₗ rowsLin L) z :=
    fun z => congrArg S (hS z)
  have hcU : ChainIn (Uset L) c := by
    intro s hs t
    obtain ⟨z, hz, hzx⟩ := hcX s hs t
    refine ⟨z, hz, hzx, fun h0 => ?_⟩
    obtain ⟨j, hj⟩ := hL z hz ⟨⟨s, Finsupp.mem_support_iff.mpr hs⟩, t, hzx.symm⟩
    apply hj
    have h1 := congrFun h0 j
    rw [rowsLin_apply] at h1
    exact h1
  obtain ⟨c', hc'⟩ := chain_lift hcU
  have hc'C : IsCycle c' :=
    isCycle_of_pushChain_injective (inclC (Uset L)) (inclC_injective (Uset L))
      (by rw [hc']; exact hcC)
  obtain ⟨b', hb'⟩ := homotopy_boundary_all (retractH L (S ∘ₗ rowsLin L) hLM) c' hc'C
  have hcomp : (inclC (Pn n)).comp (fT L (S ∘ₗ rowsLin L) hLM 0) = inclC (Uset L) :=
    ContinuousMap.ext (fun x => fT_zero_val L _ hLM x)
  have h0 : pushChain ((inclC (Pn n)).comp (fT L (S ∘ₗ rowsLin L) hLM 0)) c' = c := by
    rw [hcomp, hc']
  have hFY : ∀ x, (inclC (Pn n)).comp (fT L (S ∘ₗ rowsLin L) hLM 1) x ∈
      Yset (S ∘ₗ rowsLin L) := fun x => fT_one_mem L _ hLM hMM x
  obtain ⟨y, hyP, hFy⟩ : ∃ y ∈ Pn n,
      ∀ x, (inclC (Pn n)).comp (fT L (S ∘ₗ rowsLin L) hLM 1) x = y := by
    by_cases hne : Nonempty ↥(Uset L)
    · obtain ⟨x0⟩ := hne
      exact ⟨_, Yset_subset _ (hFY x0), fun x => Yset_rank_one_eq L S (hFY x) (hFY x0)⟩
    · refine ⟨projPt (Pi.single 0 1), ⟨Pi.single 0 1, ?_, rfl⟩, fun x => (hne ⟨x⟩).elim⟩
      intro h
      have h1 := congrFun h 0
      simp at h1
  have hpush := pushChain_const_eq_boundary _ y hFy c'
  refine ⟨pushChain (inclC (Pn n)) b' +
      Finsupp.single (constSimplex (1 + 1) y) (c'.sum fun _ q => q), ?_, ?_⟩
  · exact chainIn_add_dr (chainIn_pushChain_univ _ (fun x => x.property) b')
      (chainIn_single_const hyP _)
  · rw [map_add, ← hpush, boundary_pushChain, hb', map_sub, pushChain_comp, pushChain_comp, h0]
    exact sub_add_cancel _ _

/-- **DRi in degree 1 for X = P^n**, in the exact shape of bridge-PF.H1 at m = 1. The period
premise is not used: every smooth 1-cycle of P^n bounds. -/
theorem dri_deg1_Pn :
    ∀ (n d : ℕ), SmoothProj n d (Pn n) →
    ∀ (c : Chain 1 (HSpace n)), ChainIn (Pn n) c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) 1, (∀ r : ℕ, ContDiff ℝ r ω) →
      (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)),
        HolLiftInto (Pn n) U g →
        ∀ u ∈ U, ∀ v : Fin (1 + 1) → HChartSpace d,
          extDeriv ω (projPt (g u)) (fun j => fderiv ℝ (fun t => projPt (g t)) u (v j)) = 0) →
      period ω c = 0) →
    ∃ b : Chain (1 + 1) (HSpace n), ChainIn (Pn n) b ∧ boundary 1 b = c :=
  fun n _ _ c hcX hcS hcC _ => pn_cycle1_bounds n c hcX hcS hcC

end DeRham1

end OMA.S_wp_hodge_conjecture


namespace OMA.S_wp_hodge_conjecture

section DeRham0Full

open Topology

/-- `SmoothProj` forces X to be path-connected: it is connected, and the chart images of small
balls are path-connected neighbourhoods (the continuous left inverse `h` makes them open in X). -/
theorem isPathConnected_of_smoothProj {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    IsPathConnected X := by
  rw [isPathConnected_iff_pathConnectedSpace]
  haveI : ConnectedSpace X := isConnected_iff_connectedSpace.mp hX.2.1
  haveI : LocallyPathConnectedSpace X := by
    refine ⟨fun x => Filter.hasBasis_self.mpr ?_⟩
    intro t ht
    obtain ⟨U, V, g, h, ⟨hUo, hgd, hgX⟩, hVo, hxV, himg, hhc, hhg, -⟩ := hX.2.2 x.1 x.2
    have hφc : ContinuousOn (fun u => projPt (g u)) U :=
      (continuousOn_projPt n).comp hgd.continuousOn
        (fun u hu => Set.mem_compl_singleton_iff.mpr (hgX u hu).1)
    have hxim : x.1 ∈ (fun u => projPt (g u)) '' U := by
      rw [himg]
      exact ⟨x.2, hxV⟩
    obtain ⟨u0, hu0U, hu0⟩ := hxim
    have hu0' : projPt (g u0) = x.1 := hu0
    have hhu0 : h x.1 = u0 := by
      rw [← hu0']
      exact hhg u0 hu0U
    obtain ⟨T, hT, hTt⟩ := (mem_nhds_subtype X x t).mp ht
    have hφT : (fun u => projPt (g u)) ⁻¹' T ∈ 𝓝 u0 := by
      apply (hφc.continuousAt (hUo.mem_nhds hu0U)).preimage_mem_nhds
      show T ∈ 𝓝 (projPt (g u0))
      rw [hu0']
      exact hT
    obtain ⟨r, hr, hrsub⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem (hUo.mem_nhds hu0U) hφT)
    have hBU : Metric.ball u0 r ⊆ U := fun b hb => (hrsub hb).1
    have hBX : (fun u => projPt (g u)) '' Metric.ball u0 r ⊆ X := by
      rintro _ ⟨b, hb, rfl⟩
      exact (hgX b (hBU hb)).2
    have hcw : ContinuousWithinAt h (X ∩ V) x.1 := hhc x.1 ⟨x.2, hxV⟩
    have hB : Metric.ball u0 r ∈ 𝓝 (h x.1) := by
      rw [hhu0]
      exact Metric.ball_mem_nhds u0 hr
    obtain ⟨O, hOo, hxO, hOsub⟩ := mem_nhdsWithin.mp (hcw.preimage_mem_nhdsWithin hB)
    refine ⟨Subtype.val ⁻¹' ((fun u => projPt (g u)) '' Metric.ball u0 r), ?_, ?_, ?_⟩
    · have hW : Subtype.val ⁻¹' (O ∩ V) ∈ 𝓝 x :=
        ((hOo.inter hVo).preimage continuous_subtype_val).mem_nhds ⟨hxO, hxV⟩
      apply Filter.mem_of_superset hW
      intro y hy
      have hyO : y.1 ∈ O := hy.1
      have hyV : y.1 ∈ V := hy.2
      have hyim : y.1 ∈ (fun u => projPt (g u)) '' U := by
        rw [himg]
        exact ⟨y.2, hyV⟩
      obtain ⟨b, hbU, hb⟩ := hyim
      have hb' : projPt (g b) = y.1 := hb
      have hhy : h y.1 ∈ Metric.ball u0 r := hOsub ⟨hyO, y.2, hyV⟩
      rw [← hb', hhg b hbU] at hhy
      exact ⟨b, hhy, hb'⟩
    · exact (((convex_ball u0 r).isPathConnected (Metric.nonempty_ball.mpr hr)).image'
        (hφc.mono hBU)).preimage_coe hBX
    · intro y hy
      obtain ⟨b, hb, hby⟩ := hy
      have hby' : projPt (g b) = y.1 := hby
      apply hTt
      show y.1 ∈ T
      rw [← hby']
      exact (hrsub hb).2
  exact PathConnectedSpace.of_locallyPathConnectedSpace

/-- **DRi in degree 0**, exactly bridge-PF.H1 at m = 0: no extra hypothesis. -/
theorem dri_deg0 :
    ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ (c : Chain 0 (HSpace n)), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) 0, (∀ r : ℕ, ContDiff ℝ r ω) →
      (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)), HolLiftInto X U g →
        ∀ u ∈ U, ∀ v : Fin (0 + 1) → HChartSpace d,
          extDeriv ω (projPt (g u)) (fun j => fderiv ℝ (fun t => projPt (g t)) u (v j)) = 0) →
      period ω c = 0) →
    ∃ b : Chain (0 + 1) (HSpace n), ChainIn X b ∧ boundary 0 b = c :=
  fun n d X hX c hcX _ _ hper =>
    dri_deg0_of_isPathConnected n d X (isPathConnected_of_smoothProj hX) c hcX hper

end DeRham0Full

end OMA.S_wp_hodge_conjecture
#print axioms OMA.S_wp_hodge_conjecture.bounds_of_sum_zero
#print axioms OMA.S_wp_hodge_conjecture.dri_deg0_of_isPathConnected
#print axioms OMA.S_wp_hodge_conjecture.dri_deg0_smoothProj_of_isPathConnected
#print axioms OMA.S_wp_hodge_conjecture.dri_deg0_Pn
#print axioms OMA.DeRhamAvoid.ae_avoids_carrier1
#print axioms OMA.S_wp_hodge_conjecture.pn_cycle1_bounds
#print axioms OMA.S_wp_hodge_conjecture.dri_deg1_Pn
#print axioms OMA.S_wp_hodge_conjecture.isPathConnected_of_smoothProj
#print axioms OMA.S_wp_hodge_conjecture.dri_deg0
