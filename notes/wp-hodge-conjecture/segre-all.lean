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

import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Data.Fintype.BigOperators

/-!
# segre-all.lean  (owner: hodge-segre)   `main` of statement.lean holds for X = P^p × P^q (Segre), d = p + q

`main_holds_for_segre`: for any bijection `e : Fin (p+1) × Fin (q+1) ≃ Fin (n+1)`, the Segre
variety `Segre e = {[x ⊗ y]} ⊆ P^n` satisfies `SmoothProj n (p + q)`, and every smooth rational
2k-cycle on it is homologous, inside it, to a cycle carried by a set `Y ⊆ Segre e` with
`SmallSupport n k Y`. `main_holds_for_segre_std` is the instance `n = pq + p + q`.

THIS IS NOT A PROOF OF THE HODGE CONJECTURE. `P^p × P^q` is a classically known case (all of its
homology is algebraic); the period hypothesis of `main` is not used.

Contents, in order: statement definitions (verbatim from `statement.lean`); `Push`, `Projective`,
`num`, `Bridge` (homotopy invariance), chart lemmas, `carrier`, copied from the checked
pn-all.lean (hodge-pn; Block 3 pattern of @Baseball6438); then the stages segre-1-core (abstract
one-shot lemma), segre-2-avoid (structured avoidance), segre-3-alg (Segre algebra and the
homotopy), segre-4-main (assembly), segre-5-smooth (`SmoothProj`). Paper proof: NEXT-CASE.md
(hodge-cases); differences are recorded in SEGRE-NOTES.md.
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

section NumCopy
variable {n : ℕ}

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

end NumCopy

/-! ## The bridge to Mathlib's singular chain complex (copied from pn-all.lean, hodge-pn) -/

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

/-! ## Chart lemmas for P^n (copied from pn-all.lean, section Smooth, hodge-pn) -/

section SmoothCopy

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

end SmoothCopy

/-! ## Stage 1 (hodge-segre): the abstract one-shot lemma and the matrix-family homotopy -/

section Core

/-- **The abstract one-shot lemma.** `X`, `W`, `Y` are arbitrary subsets of the matrix space.
If a cycle lies in `W`, and the inclusion `W ⊆ X` is homotopic inside `X` to a map with values
in a small set `Y ⊆ X`, then the conclusion of `main` holds for that cycle. Homotopy invariance
`HI` is a hypothesis here (it is `homotopy_boundary_all` of pn-all.lean). -/
theorem core_of_homotopy
    (HI : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f g : C(A, B)},
      ContinuousMap.Homotopy f g → ∀ {m : ℕ} (c : Chain m A), IsCycle c →
        ∃ b : Chain (m + 1) B, boundary m b = pushChain f c - pushChain g c)
    {n k m : ℕ} {X W Y : Set (HSpace n)} (hYX : Y ⊆ X) (hY : SmallSupport n k Y)
    (f0 f1 : C(↥W, ↥X)) (F : ContinuousMap.Homotopy f0 f1)
    (h0 : ∀ x : ↥W, ((f0 x : ↥X) : HSpace n) = (x : HSpace n))
    (h1 : ∀ x : ↥W, ((f1 x : ↥X) : HSpace n) ∈ Y)
    (c : Chain m (HSpace n)) (hcW : ChainIn W c) (hcC : IsCycle c) :
    ∃ Y' : Set (HSpace n), Y' ⊆ X ∧ SmallSupport n k Y' ∧
      ∃ a : Chain m (HSpace n), ChainIn Y' a ∧ IsCycle a ∧
        ∃ b : Chain (m + 1) (HSpace n), ChainIn X b ∧ boundary m b = c - a := by
  obtain ⟨c', hc'⟩ := chain_lift hcW
  have hc'C : IsCycle c' :=
    isCycle_of_pushChain_injective (inclC W) (inclC_injective W) (by rw [hc']; exact hcC)
  obtain ⟨b', hb'⟩ := HI F c' hc'C
  have hcomp : (inclC X).comp f0 = inclC W := ContinuousMap.ext (fun x => h0 x)
  have h0' : pushChain ((inclC X).comp f0) c' = c := by
    rw [hcomp, hc']
  refine ⟨Y, hYX, hY,
    pushChain ((inclC X).comp f1) c',
    chainIn_pushChain_univ _ (fun x => h1 x) c',
    isCycle_pushChain _ hc'C,
    pushChain (inclC X) b',
    chainIn_pushChain_univ _ (fun x => x.property) b', ?_⟩
  rw [boundary_pushChain, hb', map_sub, pushChain_comp, pushChain_comp, h0']

end Core

section Family
variable {n : ℕ}

/-- Matrix times vector. -/
def mulV (B : Fin (n + 1) → Fin (n + 1) → ℂ) (z : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  fun i => ∑ a, B i a * z a

/-- The map `x ↦ B x B^* / tr (B x B^*)` on matrices. -/
noncomputable def NmapF (B : Fin (n + 1) → Fin (n + 1) → ℂ) (x : HSpace n) : HSpace n :=
  fun ij => num B x ij.1 ij.2 / ∑ l, num B x l l

theorem num_projPt_mulV (B : Fin (n + 1) → Fin (n + 1) → ℂ) (z : Fin (n + 1) → ℂ)
    (i j : Fin (n + 1)) :
    num B (projPt z) i j = mulV B z i * star (mulV B z j) / (∑ l, z l * star (z l)) :=
  num_projPt B z i j

theorem NmapF_projPt (B : Fin (n + 1) → Fin (n + 1) → ℂ) {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    NmapF B (projPt z) = projPt (mulV B z) := by
  funext ij
  have hD := normSum_ne_zero' hz
  show num B (projPt z) ij.1 ij.2 / ∑ l, num B (projPt z) l l =
    mulV B z ij.1 * star (mulV B z ij.2) / ∑ l, mulV B z l * star (mulV B z l)
  simp only [num_projPt_mulV]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hD]

theorem NmapF_eq (B : Fin (n + 1) → Fin (n + 1) → ℂ) {x : HSpace n} {z : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hx : projPt z = x) : NmapF B x = projPt (mulV B z) := by
  subst hx
  exact NmapF_projPt B hz

theorem NmapF_den_ne_zero (B : Fin (n + 1) → Fin (n + 1) → ℂ) {z : Fin (n + 1) → ℂ} (hz : z ≠ 0)
    (hB : mulV B z ≠ 0) : (∑ l, num B (projPt z) l l) ≠ 0 := by
  simp only [num_projPt_mulV]
  rw [← Finset.sum_div]
  exact div_ne_zero (normSum_ne_zero' hB) (normSum_ne_zero' hz)

theorem NmapF_den_ne_zero' (B : Fin (n + 1) → Fin (n + 1) → ℂ) {x : HSpace n}
    {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hx : projPt z = x)
    (hB : mulV B z ≠ 0) : (∑ l, num B x l l) ≠ 0 := by
  subst hx
  exact NmapF_den_ne_zero B hz hB

theorem continuous_num_family {T : Type} [TopologicalSpace T]
    (Bf : T → Fin (n + 1) → Fin (n + 1) → ℂ) (hB : Continuous Bf)
    (xf : T → HSpace n) (hx : Continuous xf) (i j : Fin (n + 1)) :
    Continuous (fun s => num (Bf s) (xf s) i j) := by
  have hBe : ∀ a b : Fin (n + 1), Continuous (fun s => Bf s a b) :=
    fun a b => (continuous_apply b).comp ((continuous_apply a).comp hB)
  have hxe : ∀ ab : Fin (n + 1) × Fin (n + 1), Continuous (fun s => xf s ab) :=
    fun ab => (continuous_apply ab).comp hx
  show Continuous (fun s => ∑ a, ∑ b, Bf s i a * xf s (a, b) * star (Bf s j b))
  refine continuous_finsetSum _ (fun a _ => continuous_finsetSum _ (fun b _ => ?_))
  exact ((hBe i a).mul (hxe (a, b))).mul (hBe j b).star

set_option maxHeartbeats 400000 in
/-- **The matrix-family form.** The homotopy is `F (t, x) = projPt (B (t, x) · z)` for one lift
`z` of `x`, where `B` is a continuous family of matrices on `[0,1] × W`. -/
theorem family_core
    (HI : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f g : C(A, B)},
      ContinuousMap.Homotopy f g → ∀ {m : ℕ} (c : Chain m A), IsCycle c →
        ∃ b : Chain (m + 1) B, boundary m b = pushChain f c - pushChain g c)
    {k m : ℕ} {X W Y : Set (HSpace n)} (hYX : Y ⊆ X) (hY : SmallSupport n k Y)
    (Bf : ↥unitInterval × ↥W → Fin (n + 1) → Fin (n + 1) → ℂ) (hBc : Continuous Bf)
    (hlift : ∀ x : ↥W, ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = (x : HSpace n) ∧
      (∀ t : ↥unitInterval, mulV (Bf (t, x)) z ≠ 0 ∧ projPt (mulV (Bf (t, x)) z) ∈ X) ∧
      projPt (mulV (Bf (0, x)) z) = projPt z ∧
      projPt (mulV (Bf (1, x)) z) ∈ Y)
    (c : Chain m (HSpace n)) (hcW : ChainIn W c) (hcC : IsCycle c) :
    ∃ Y' : Set (HSpace n), Y' ⊆ X ∧ SmallSupport n k Y' ∧
      ∃ a : Chain m (HSpace n), ChainIn Y' a ∧ IsCycle a ∧
        ∃ b : Chain (m + 1) (HSpace n), ChainIn X b ∧ boundary m b = c - a := by
  have hmem : ∀ pr : ↥unitInterval × ↥W, NmapF (Bf pr) (pr.2 : HSpace n) ∈ X := by
    rintro ⟨t, x⟩
    obtain ⟨z, hz, hzx, hall, _, _⟩ := hlift x
    show NmapF (Bf (t, x)) (x : HSpace n) ∈ X
    rw [NmapF_eq (Bf (t, x)) hz hzx]
    exact (hall t).2
  have hnum : ∀ i j : Fin (n + 1), Continuous (fun pr : ↥unitInterval × ↥W =>
      num (Bf pr) (pr.2 : HSpace n) i j) :=
    fun i j => continuous_num_family Bf hBc (fun pr : ↥unitInterval × ↥W => (pr.2 : HSpace n))
      (continuous_subtype_val.comp continuous_snd) i j
  have hne : ∀ pr : ↥unitInterval × ↥W, (∑ l, num (Bf pr) (pr.2 : HSpace n) l l) ≠ 0 := by
    rintro ⟨t, x⟩
    obtain ⟨z, hz, hzx, hall, _, _⟩ := hlift x
    exact NmapF_den_ne_zero' (Bf (t, x)) hz hzx (hall t).1
  have hcont : Continuous (fun pr : ↥unitInterval × ↥W => NmapF (Bf pr) (pr.2 : HSpace n)) := by
    refine continuous_pi (fun ij => ?_)
    have hden : Continuous (fun pr : ↥unitInterval × ↥W =>
        ∑ l, num (Bf pr) (pr.2 : HSpace n) l l) :=
      continuous_finsetSum _ (fun l _ => hnum l l)
    exact Continuous.div (hnum ij.1 ij.2) hden hne
  let Hm : C(↥unitInterval × ↥W, ↥X) :=
    ⟨fun pr => ⟨NmapF (Bf pr) (pr.2 : HSpace n), hmem pr⟩, Continuous.subtype_mk hcont _⟩
  let f0 : C(↥W, ↥X) :=
    ⟨fun x => Hm (0, x), Hm.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let f1 : C(↥W, ↥X) :=
    ⟨fun x => Hm (1, x), Hm.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let F : ContinuousMap.Homotopy f0 f1 :=
    { toContinuousMap := Hm
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  refine core_of_homotopy HI hYX hY f0 f1 F ?_ ?_ c hcW hcC
  · intro x
    obtain ⟨z, hz, hzx, _, h0, _⟩ := hlift x
    show NmapF (Bf (0, x)) (x : HSpace n) = (x : HSpace n)
    rw [NmapF_eq (Bf (0, x)) hz hzx, h0, hzx]
  · intro x
    obtain ⟨z, hz, hzx, _, _, h1⟩ := hlift x
    show NmapF (Bf (1, x)) (x : HSpace n) ∈ Y
    rw [NmapF_eq (Bf (1, x)) hz hzx]
    exact h1

end Family

end OMA.S_wp_hodge_conjecture

namespace OMA.HodgeChainAvoidance
open OMA.S_wp_hodge_conjecture

/-- The literal union of the simplex images with nonzero coefficients
(copied from pn-all.lean, there from @Baseball6438). -/
def carrier {n j : ℕ} (c : Chain j (HSpace n)) : Set (HSpace n) :=
  {p | ∃ s : ↥c.support, ∃ t, s.val t = p}

end OMA.HodgeChainAvoidance

namespace OMA.S_wp_hodge_conjecture

open MeasureTheory
open scoped BigOperators

/-! ## Segre: basic definitions (hodge-segre) -/

section SegreDefs
variable {p q n : ℕ} (e : Fin (p + 1) × Fin (q + 1) ≃ Fin (n + 1))

/-- Matrix times vector, any square size. -/
def mv {r : ℕ} (A : Fin (r + 1) → Fin (r + 1) → ℂ) (x : Fin (r + 1) → ℂ) : Fin (r + 1) → ℂ :=
  fun i => ∑ m, A i m * x m

/-- The Segre product `x ⊗ y` in the homogeneous coordinates indexed through `e`. -/
def tens (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) : Fin (n + 1) → ℂ :=
  fun c => x (e.symm c).1 * y (e.symm c).2

/-- The Segre variety `P^p × P^q ⊆ P^n`, in the projector model. -/
def Segre : Set (HSpace n) := {P | ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ projPt (tens e x y) = P}

theorem tens_apply (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) (m : Fin (p + 1)) (l : Fin (q + 1)) :
    tens e x y (e (m, l)) = x m * y l := by
  show x (e.symm (e (m, l))).1 * y (e.symm (e (m, l))).2 = x m * y l
  rw [Equiv.symm_apply_apply]

theorem tens_ne_zero {x : Fin (p + 1) → ℂ} {y : Fin (q + 1) → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    tens e x y ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, x m ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨l, hl⟩ : ∃ l, y l ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  intro h
  have h1 := congrFun h (e (m, l))
  rw [tens_apply] at h1
  exact mul_ne_zero hm hl h1

/-- Index type of the parameter space: the entries of the two matrices `g`, `h`. -/
abbrev PIdx (p q : ℕ) := (Fin (p + 1) × Fin (p + 1)) ⊕ (Fin (q + 1) × Fin (q + 1))

/-- Parameter space: a pair of square matrices `(g, h)`. -/
abbrev Par (p q : ℕ) := PIdx p q → ℂ

def gOf (θ : Par p q) : Fin (p + 1) → Fin (p + 1) → ℂ := fun r m => θ (Sum.inl (r, m))
def hOf (θ : Par p q) : Fin (q + 1) → Fin (q + 1) → ℂ := fun r l => θ (Sum.inr (r, l))

/-- `θ = (g, h)` is good for the chain `c`: no point of the carrier lies on a product of flag
pieces `{first i coordinates of g x vanish} × {first j coordinates of h y vanish}` with
`i + j = k' + 1` (complex codimension `k' + 1`). -/
def GoodFor {k' : ℕ} (c : Chain (2 * k') (HSpace n)) (θ : Par p q) : Prop :=
  ∀ x y, x ≠ 0 → y ≠ 0 → projPt (tens e x y) ∈ OMA.HodgeChainAvoidance.carrier c →
    ∀ i j : ℕ, i + j = k' + 1 → i ≤ p + 1 → j ≤ q + 1 →
      ¬ ((∀ r : Fin (p + 1), r.val < i → mv (gOf θ) x r = 0) ∧
         (∀ r : Fin (q + 1), r.val < j → mv (hOf θ) y r = 0))

end SegreDefs

/-! ## Stage 2 (hodge-segre): structured avoidance

`pivot_null` is the abstract measure lemma: `k + 1` linear equations on a parameter vector `θ`,
with coefficients depending differentiably on `k` complex chart parameters `u`, each equation
having its own pivot unknown, cut out a Haar-null set of `θ`. It is the argument of
`ae_avoids_carrier` (pn-all.lean, @Baseball6438) with the pivots allowed to sit anywhere. -/

section PivotNull

theorem optElim_some {α β : Type} {o : Option α} {a : α} (h : o = some a) (d : β) (f : α → β) :
    o.elim d f = f a := by
  subst h
  rfl

theorem optElim_none {α β : Type} {o : Option α} (h : o = none) (d : β) (f : α → β) :
    o.elim d f = d := by
  subst h
  rfl

variable {ι : Type} {k : ℕ}

/-- Which pivot (if any) sits at the index `idx`. -/
noncomputable def pivSel (piv : Fin (k + 1) → ι) (idx : ι) : Option (Fin (k + 1)) :=
  @dite _ (∃ a, piv a = idx) (Classical.propDecidable _)
    (fun h => some (Classical.choose h)) (fun _ => none)

theorem pivSel_piv {piv : Fin (k + 1) → ι} (hpiv : Function.Injective piv) (a : Fin (k + 1)) :
    pivSel piv (piv a) = some a := by
  have h : ∃ b, piv b = piv a := ⟨a, rfl⟩
  unfold pivSel
  rw [dif_pos h]
  exact congrArg some (hpiv (Classical.choose_spec h))

theorem pivSel_some {piv : Fin (k + 1) → ι} {idx : ι} {a : Fin (k + 1)}
    (h : pivSel piv idx = some a) : piv a = idx := by
  unfold pivSel at h
  by_cases hex : ∃ b, piv b = idx
  · rw [dif_pos hex] at h
    have h2 : Classical.choose hex = a := Option.some.inj h
    rw [← h2]
    exact Classical.choose_spec hex
  · rw [dif_neg hex] at h
    exact absurd h.symm (Option.some_ne_none a)

/-- The chart parameters: the first `k` pivot entries. -/
def pivChart (piv : Fin (k + 1) → ι) (θ : ι → ℂ) : HChartSpace k :=
  fun a => θ (piv a.castSucc)

/-- Keep the non-pivot entries; correct each pivot entry so that its equation holds. -/
noncomputable def pivRecover [Fintype ι] (piv : Fin (k + 1) → ι)
    (coef : HChartSpace k → Fin (k + 1) → ι → ℂ) (θ : ι → ℂ) : ι → ℂ :=
  fun idx => (pivSel piv idx).elim (θ idx)
    (fun a => θ idx - (∑ idx', coef (pivChart piv θ) a idx' * θ idx') /
      coef (pivChart piv θ) a idx)

/-- The last pivot entry is zero: a null coordinate slice. -/
def pivDom (piv : Fin (k + 1) → ι) (coef : HChartSpace k → Fin (k + 1) → ι → ℂ) :
    Set (ι → ℂ) :=
  {θ | θ (piv (Fin.last k)) = 0 ∧ ∀ a, coef (pivChart piv θ) a (piv a) ≠ 0}

theorem pivRecover_some [Fintype ι] {piv : Fin (k + 1) → ι}
    (coef : HChartSpace k → Fin (k + 1) → ι → ℂ) (θ : ι → ℂ) {idx : ι} {a : Fin (k + 1)}
    (h : pivSel piv idx = some a) :
    pivRecover piv coef θ idx =
      θ idx - (∑ idx', coef (pivChart piv θ) a idx' * θ idx') / coef (pivChart piv θ) a idx :=
  optElim_some h (θ idx)
    (fun a => θ idx - (∑ idx', coef (pivChart piv θ) a idx' * θ idx') /
      coef (pivChart piv θ) a idx)

theorem pivRecover_none [Fintype ι] {piv : Fin (k + 1) → ι}
    (coef : HChartSpace k → Fin (k + 1) → ι → ℂ) (θ : ι → ℂ) {idx : ι}
    (h : pivSel piv idx = none) : pivRecover piv coef θ idx = θ idx :=
  optElim_none h (θ idx)
    (fun a => θ idx - (∑ idx', coef (pivChart piv θ) a idx' * θ idx') /
      coef (pivChart piv θ) a idx)

theorem pivDom_null [Fintype ι] (piv : Fin (k + 1) → ι)
    (coef : HChartSpace k → Fin (k + 1) → ι → ℂ) :
    (Measure.addHaar : Measure (ι → ℂ)) (pivDom piv coef) = 0 := by
  let S : Submodule ℝ (ι → ℂ) :=
    { carrier := {θ | θ (piv (Fin.last k)) = 0}
      zero_mem' := rfl
      add_mem' := by intro a b ha hb; change a _ + b _ = 0; rw [ha, hb, add_zero]
      smul_mem' := by intro r a ha; change r • a _ = 0; rw [ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ => (1 : ℂ)) ∈ S := by rw [he]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from h1)
  exact measure_mono_null (t := (S : Set (ι → ℂ))) (fun _ h => h.1)
    (Measure.addHaar_submodule Measure.addHaar S hS)

theorem pivRecover_image_null [Fintype ι] (piv : Fin (k + 1) → ι)
    (coef : HChartSpace k → Fin (k + 1) → ι → ℂ)
    (hdiff : ∀ a idx, Differentiable ℝ (fun u => coef u a idx)) :
    (Measure.addHaar : Measure (ι → ℂ)) (pivRecover piv coef '' pivDom piv coef) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _
    (pivDom_null piv coef)
  intro θ hθ
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (pivChart piv) θ := by
    apply differentiableAt_pi.mpr
    intro b
    exact differentiableAt_apply (piv b.castSucc) θ
  have hc : ∀ (a : Fin (k + 1)) (idx' : ι),
      DifferentiableAt ℝ (fun θ' : ι → ℂ => coef (pivChart piv θ') a idx') θ :=
    fun a idx' => DifferentiableAt.comp (g := fun u => coef u a idx') (f := pivChart piv) θ
      (hdiff a idx').differentiableAt hp
  apply differentiableAt_pi.mpr
  intro idx
  cases h : pivSel piv idx with
  | none =>
    have hf : (fun θ' : ι → ℂ => pivRecover piv coef θ' idx) = fun θ' => θ' idx :=
      funext (fun θ' => pivRecover_none coef θ' h)
    have key : DifferentiableAt ℝ (fun θ' : ι → ℂ => θ' idx) θ := differentiableAt_apply idx θ
    exact (congrArg (fun F : (ι → ℂ) → ℂ => DifferentiableAt ℝ F θ) hf).mpr key
  | some a =>
    have hpa : piv a = idx := pivSel_some h
    have hf : (fun θ' : ι → ℂ => pivRecover piv coef θ' idx) = fun θ' =>
        θ' idx - (∑ idx', coef (pivChart piv θ') a idx' * θ' idx') *
          (coef (pivChart piv θ') a idx)⁻¹ :=
      funext (fun θ' => by rw [pivRecover_some coef θ' h, div_eq_mul_inv])
    have hs : DifferentiableAt ℝ
        (fun θ' : ι → ℂ => ∑ idx', coef (pivChart piv θ') a idx' * θ' idx') θ :=
      DifferentiableAt.fun_sum (fun idx' _ => (hc a idx').mul (differentiableAt_apply idx' θ))
    have hne : coef (pivChart piv θ) a idx ≠ 0 := by
      rw [← hpa]
      exact hθ.2 a
    have h1 : DifferentiableAt ℝ (fun θ' : ι → ℂ => θ' idx) θ := differentiableAt_apply idx θ
    have key : DifferentiableAt ℝ (fun θ' : ι → ℂ =>
        θ' idx - (∑ idx', coef (pivChart piv θ') a idx' * θ' idx') *
          (coef (pivChart piv θ') a idx)⁻¹) θ :=
      h1.sub (hs.mul ((hc a idx).inv hne))
    exact (congrArg (fun F : (ι → ℂ) → ℂ => DifferentiableAt ℝ F θ) hf).mpr key

/-- Encoding a bad `θ` and its chart parameter recovers `θ`. -/
theorem pivot_in_image [Fintype ι] {piv : Fin (k + 1) → ι} (hpiv : Function.Injective piv)
    (coef : HChartSpace k → Fin (k + 1) → ι → ℂ)
    (hoff : ∀ u a b, a ≠ b → coef u a (piv b) = 0)
    (u : HChartSpace k) (hne : ∀ a, coef u a (piv a) ≠ 0) (θ : ι → ℂ)
    (heq : ∀ a, ∑ idx, coef u a idx * θ idx = 0) :
    θ ∈ pivRecover piv coef '' pivDom piv coef := by
  let θ0 : ι → ℂ := fun idx => (pivSel piv idx).elim (θ idx)
    (fun a => (Fin.lastCases (0 : ℂ) u a : ℂ))
  have h0piv : ∀ a, θ0 (piv a) = (Fin.lastCases (0 : ℂ) u a : ℂ) := fun a =>
    optElim_some (pivSel_piv hpiv a) (θ (piv a)) (fun a => (Fin.lastCases (0 : ℂ) u a : ℂ))
  have h0non : ∀ idx, pivSel piv idx = none → θ0 idx = θ idx := fun idx h =>
    optElim_none h (θ idx) (fun a => (Fin.lastCases (0 : ℂ) u a : ℂ))
  have hp : pivChart piv θ0 = u := by
    funext b
    show θ0 (piv b.castSucc) = u b
    rw [h0piv, Fin.lastCases_castSucc]
  have hlast : θ0 (piv (Fin.last k)) = 0 := by
    rw [h0piv, Fin.lastCases_last]
  have hdom : θ0 ∈ pivDom piv coef := by
    refine ⟨hlast, fun a => ?_⟩
    rw [hp]
    exact hne a
  refine ⟨θ0, hdom, ?_⟩
  funext idx
  cases h : pivSel piv idx with
  | none =>
    rw [pivRecover_none coef θ0 h]
    exact h0non idx h
  | some a =>
    have hpa : piv a = idx := pivSel_some h
    subst hpa
    rw [pivRecover_some coef θ0 h, hp]
    have hd : ∑ idx', coef u a idx' * (θ0 idx' - θ idx') =
        coef u a (piv a) * (θ0 (piv a) - θ (piv a)) := by
      refine Finset.sum_eq_single (piv a) (fun idx' _ hne' => ?_)
        (fun hn => absurd (Finset.mem_univ _) hn)
      cases h' : pivSel piv idx' with
      | none => rw [h0non idx' h', sub_self, mul_zero]
      | some b =>
        have hpb : piv b = idx' := pivSel_some h'
        have hab : a ≠ b := by
          intro hab
          apply hne'
          rw [← hpb, hab]
        rw [← hpb, hoff u a b hab, zero_mul]
    have hsum : ∑ idx', coef u a idx' * θ0 idx' =
        coef u a (piv a) * (θ0 (piv a) - θ (piv a)) := by
      have h1 : ∑ idx', coef u a idx' * θ0 idx' =
          ∑ idx', coef u a idx' * (θ0 idx' - θ idx') + ∑ idx', coef u a idx' * θ idx' := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun idx' _ => by ring)
      rw [h1, hd, heq a, add_zero]
    rw [hsum, mul_div_cancel_left₀ _ (hne a)]
    ring

/-- **The abstract avoidance lemma.** -/
theorem pivot_null [Fintype ι] (piv : Fin (k + 1) → ι) (hpiv : Function.Injective piv)
    (coef : HChartSpace k → Fin (k + 1) → ι → ℂ)
    (hdiff : ∀ a idx, Differentiable ℝ (fun u => coef u a idx))
    (hoff : ∀ u a b, a ≠ b → coef u a (piv b) = 0) :
    (Measure.addHaar : Measure (ι → ℂ))
      {θ | ∃ u : HChartSpace k, (∀ a, coef u a (piv a) ≠ 0) ∧
        ∀ a, ∑ idx, coef u a idx * θ idx = 0} = 0 := by
  refine measure_mono_null ?_ (pivRecover_image_null piv coef hdiff)
  rintro θ ⟨u, hne, heq⟩
  exact pivot_in_image hpiv coef hoff u hne θ heq

end PivotNull

/-! ### The flag patches -/

section Flags
variable {p q : ℕ}

/-- Pivot unknowns: column `m₀` of the first `i` rows of `g`, column `l₀` of the first `j` rows
of `h`. -/
def flagPiv {i j : ℕ} (hi : i ≤ p + 1) (hj : j ≤ q + 1) (m₀ : Fin (p + 1)) (l₀ : Fin (q + 1)) :
    Fin i ⊕ Fin j → PIdx p q :=
  fun a => Sum.elim (fun r : Fin i => (Sum.inl (Fin.castLE hi r, m₀) : PIdx p q))
    (fun r : Fin j => (Sum.inr (Fin.castLE hj r, l₀) : PIdx p q)) a

/-- Coefficients of the equations "row `r` of `g` kills `ξ`" and "row `r` of `h` kills `η`". -/
def flagCoef {i j : ℕ} (hi : i ≤ p + 1) (hj : j ≤ q + 1) (ξ : Fin (p + 1) → ℂ)
    (η : Fin (q + 1) → ℂ) : Fin i ⊕ Fin j → PIdx p q → ℂ :=
  fun a idx => Sum.elim
    (fun r : Fin i => Sum.elim
      (fun rm : Fin (p + 1) × Fin (p + 1) => if rm.1 = Fin.castLE hi r then ξ rm.2 else 0)
      (fun _ : Fin (q + 1) × Fin (q + 1) => (0 : ℂ)) idx)
    (fun r : Fin j => Sum.elim
      (fun _ : Fin (p + 1) × Fin (p + 1) => (0 : ℂ))
      (fun rl : Fin (q + 1) × Fin (q + 1) => if rl.1 = Fin.castLE hj r then η rl.2 else 0) idx) a

variable {i j : ℕ} (hi : i ≤ p + 1) (hj : j ≤ q + 1)

theorem flagPiv_injective (m₀ : Fin (p + 1)) (l₀ : Fin (q + 1)) :
    Function.Injective (flagPiv hi hj m₀ l₀) := by
  intro a b h
  cases a with
  | inl r =>
    cases b with
    | inl r' =>
      have h1 : (Sum.inl (Fin.castLE hi r, m₀) : PIdx p q) = Sum.inl (Fin.castLE hi r', m₀) := h
      have h2 : Fin.castLE hi r = Fin.castLE hi r' := (Prod.mk.inj (Sum.inl.inj h1)).1
      exact congrArg Sum.inl (Fin.castLE_injective hi h2)
    | inr r' =>
      have h1 : (Sum.inl (Fin.castLE hi r, m₀) : PIdx p q) = Sum.inr (Fin.castLE hj r', l₀) := h
      exact absurd h1 Sum.inl_ne_inr
  | inr r =>
    cases b with
    | inl r' =>
      have h1 : (Sum.inr (Fin.castLE hj r, l₀) : PIdx p q) = Sum.inl (Fin.castLE hi r', m₀) := h
      exact absurd h1 Sum.inr_ne_inl
    | inr r' =>
      have h1 : (Sum.inr (Fin.castLE hj r, l₀) : PIdx p q) = Sum.inr (Fin.castLE hj r', l₀) := h
      have h2 : Fin.castLE hj r = Fin.castLE hj r' := (Prod.mk.inj (Sum.inr.inj h1)).1
      exact congrArg Sum.inr (Fin.castLE_injective hj h2)

theorem flagCoef_piv_inl (m₀ : Fin (p + 1)) (l₀ : Fin (q + 1)) (ξ : Fin (p + 1) → ℂ)
    (η : Fin (q + 1) → ℂ) (r : Fin i) :
    flagCoef hi hj ξ η (Sum.inl r) (flagPiv hi hj m₀ l₀ (Sum.inl r)) = ξ m₀ := by
  show (if Fin.castLE hi r = Fin.castLE hi r then ξ m₀ else 0) = ξ m₀
  rw [if_pos rfl]

theorem flagCoef_piv_inr (m₀ : Fin (p + 1)) (l₀ : Fin (q + 1)) (ξ : Fin (p + 1) → ℂ)
    (η : Fin (q + 1) → ℂ) (r : Fin j) :
    flagCoef hi hj ξ η (Sum.inr r) (flagPiv hi hj m₀ l₀ (Sum.inr r)) = η l₀ := by
  show (if Fin.castLE hj r = Fin.castLE hj r then η l₀ else 0) = η l₀
  rw [if_pos rfl]

theorem flagCoef_off (m₀ : Fin (p + 1)) (l₀ : Fin (q + 1)) (ξ : Fin (p + 1) → ℂ)
    (η : Fin (q + 1) → ℂ) (a b : Fin i ⊕ Fin j) (hab : a ≠ b) :
    flagCoef hi hj ξ η a (flagPiv hi hj m₀ l₀ b) = 0 := by
  cases a with
  | inl r =>
    cases b with
    | inl r' =>
      show (if Fin.castLE hi r' = Fin.castLE hi r then ξ m₀ else 0) = 0
      rw [if_neg (fun h => hab (congrArg Sum.inl (Fin.castLE_injective hi h).symm))]
    | inr r' => rfl
  | inr r =>
    cases b with
    | inl r' => rfl
    | inr r' =>
      show (if Fin.castLE hj r' = Fin.castLE hj r then η l₀ else 0) = 0
      rw [if_neg (fun h => hab (congrArg Sum.inr (Fin.castLE_injective hj h).symm))]

theorem flagCoef_sum_inl (ξ : Fin (p + 1) → ℂ) (η : Fin (q + 1) → ℂ) (θ : Par p q) (r : Fin i) :
    ∑ idx, flagCoef hi hj ξ η (Sum.inl r) idx * θ idx =
      ∑ m, ξ m * θ (Sum.inl (Fin.castLE hi r, m)) := by
  have e1 := Fintype.sum_sum_type
    (fun idx : PIdx p q => flagCoef hi hj ξ η (Sum.inl r) idx * θ idx)
  have e2 : ∑ x : Fin (q + 1) × Fin (q + 1),
      flagCoef hi hj ξ η (Sum.inl r) (Sum.inr x) * θ (Sum.inr x) = 0 :=
    Finset.sum_eq_zero (fun x _ => by
      show (0 : ℂ) * θ (Sum.inr x) = 0
      exact zero_mul _)
  have e3 := Fintype.sum_prod_type
    (fun rm : Fin (p + 1) × Fin (p + 1) =>
      flagCoef hi hj ξ η (Sum.inl r) (Sum.inl rm) * θ (Sum.inl rm))
  have e4 : ∑ r' : Fin (p + 1), ∑ m : Fin (p + 1),
      flagCoef hi hj ξ η (Sum.inl r) (Sum.inl (r', m)) * θ (Sum.inl (r', m)) =
        ∑ m, ξ m * θ (Sum.inl (Fin.castLE hi r, m)) := by
    refine (Finset.sum_eq_single (Fin.castLE hi r) ?_ ?_).trans ?_
    · intro r' _ hr'
      refine Finset.sum_eq_zero (fun m _ => ?_)
      show (if r' = Fin.castLE hi r then ξ m else 0) * θ (Sum.inl (r', m)) = 0
      rw [if_neg hr', zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      show (if Fin.castLE hi r = Fin.castLE hi r then ξ m else 0) *
        θ (Sum.inl (Fin.castLE hi r, m)) = ξ m * θ (Sum.inl (Fin.castLE hi r, m))
      rw [if_pos rfl]
  calc ∑ idx, flagCoef hi hj ξ η (Sum.inl r) idx * θ idx
      = ∑ rm : Fin (p + 1) × Fin (p + 1),
          flagCoef hi hj ξ η (Sum.inl r) (Sum.inl rm) * θ (Sum.inl rm) +
        ∑ x : Fin (q + 1) × Fin (q + 1),
          flagCoef hi hj ξ η (Sum.inl r) (Sum.inr x) * θ (Sum.inr x) := e1
    _ = ∑ rm : Fin (p + 1) × Fin (p + 1),
          flagCoef hi hj ξ η (Sum.inl r) (Sum.inl rm) * θ (Sum.inl rm) := by
        rw [e2, add_zero]
    _ = ∑ r' : Fin (p + 1), ∑ m : Fin (p + 1),
          flagCoef hi hj ξ η (Sum.inl r) (Sum.inl (r', m)) * θ (Sum.inl (r', m)) := e3
    _ = ∑ m, ξ m * θ (Sum.inl (Fin.castLE hi r, m)) := e4

theorem flagCoef_sum_inr (ξ : Fin (p + 1) → ℂ) (η : Fin (q + 1) → ℂ) (θ : Par p q) (r : Fin j) :
    ∑ idx, flagCoef hi hj ξ η (Sum.inr r) idx * θ idx =
      ∑ l, η l * θ (Sum.inr (Fin.castLE hj r, l)) := by
  have e1 := Fintype.sum_sum_type
    (fun idx : PIdx p q => flagCoef hi hj ξ η (Sum.inr r) idx * θ idx)
  have e2 : ∑ x : Fin (p + 1) × Fin (p + 1),
      flagCoef hi hj ξ η (Sum.inr r) (Sum.inl x) * θ (Sum.inl x) = 0 :=
    Finset.sum_eq_zero (fun x _ => by
      show (0 : ℂ) * θ (Sum.inl x) = 0
      exact zero_mul _)
  have e3 := Fintype.sum_prod_type
    (fun rl : Fin (q + 1) × Fin (q + 1) =>
      flagCoef hi hj ξ η (Sum.inr r) (Sum.inr rl) * θ (Sum.inr rl))
  have e4 : ∑ r' : Fin (q + 1), ∑ l : Fin (q + 1),
      flagCoef hi hj ξ η (Sum.inr r) (Sum.inr (r', l)) * θ (Sum.inr (r', l)) =
        ∑ l, η l * θ (Sum.inr (Fin.castLE hj r, l)) := by
    refine (Finset.sum_eq_single (Fin.castLE hj r) ?_ ?_).trans ?_
    · intro r' _ hr'
      refine Finset.sum_eq_zero (fun l _ => ?_)
      show (if r' = Fin.castLE hj r then η l else 0) * θ (Sum.inr (r', l)) = 0
      rw [if_neg hr', zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl (fun l _ => ?_)
      show (if Fin.castLE hj r = Fin.castLE hj r then η l else 0) *
        θ (Sum.inr (Fin.castLE hj r, l)) = η l * θ (Sum.inr (Fin.castLE hj r, l))
      rw [if_pos rfl]
  calc ∑ idx, flagCoef hi hj ξ η (Sum.inr r) idx * θ idx
      = ∑ x : Fin (p + 1) × Fin (p + 1),
          flagCoef hi hj ξ η (Sum.inr r) (Sum.inl x) * θ (Sum.inl x) +
        ∑ rl : Fin (q + 1) × Fin (q + 1),
          flagCoef hi hj ξ η (Sum.inr r) (Sum.inr rl) * θ (Sum.inr rl) := e1
    _ = ∑ rl : Fin (q + 1) × Fin (q + 1),
          flagCoef hi hj ξ η (Sum.inr r) (Sum.inr rl) * θ (Sum.inr rl) := by
        rw [e2, zero_add]
    _ = ∑ r' : Fin (q + 1), ∑ l : Fin (q + 1),
          flagCoef hi hj ξ η (Sum.inr r) (Sum.inr (r', l)) * θ (Sum.inr (r', l)) := e3
    _ = ∑ l, η l * θ (Sum.inr (Fin.castLE hj r, l)) := e4

theorem flagCoef_diff {k : ℕ} (ξ : HChartSpace k → Fin (p + 1) → ℂ)
    (η : HChartSpace k → Fin (q + 1) → ℂ)
    (hξ : ∀ m, Differentiable ℝ (fun u => ξ u m)) (hη : ∀ l, Differentiable ℝ (fun u => η u l))
    (a : Fin i ⊕ Fin j) (idx : PIdx p q) :
    Differentiable ℝ (fun u => flagCoef hi hj (ξ u) (η u) a idx) := by
  cases a with
  | inl r =>
    cases idx with
    | inl rm =>
      show Differentiable ℝ (fun u => if rm.1 = Fin.castLE hi r then ξ u rm.2 else 0)
      by_cases h : rm.1 = Fin.castLE hi r
      · simp only [if_pos h]
        exact hξ rm.2
      · simp only [if_neg h]
        exact differentiable_const _
    | inr rl =>
      show Differentiable ℝ (fun _ : HChartSpace k => (0 : ℂ))
      exact differentiable_const _
  | inr r =>
    cases idx with
    | inl rm =>
      show Differentiable ℝ (fun _ : HChartSpace k => (0 : ℂ))
      exact differentiable_const _
    | inr rl =>
      show Differentiable ℝ (fun u => if rl.1 = Fin.castLE hj r then η u rl.2 else 0)
      by_cases h : rl.1 = Fin.castLE hj r
      · simp only [if_pos h]
        exact hη rl.2
      · simp only [if_neg h]
        exact differentiable_const _

/-- The set of parameters `θ = (g, h)` for which some chart point `u` has: the first `i` rows of
`g` kill `ξ u`, the first `j` rows of `h` kill `η u`, and the pivot entries of `ξ u`, `η u` are
nonzero. -/
def flagBad (k i j : ℕ) (m₀ : Fin (p + 1)) (l₀ : Fin (q + 1))
    (ξ : HChartSpace k → Fin (p + 1) → ℂ) (η : HChartSpace k → Fin (q + 1) → ℂ) :
    Set (Par p q) :=
  {θ | i + j = k + 1 ∧ ∃ u : HChartSpace k, ξ u m₀ ≠ 0 ∧ η u l₀ ≠ 0 ∧
      (∀ r : Fin (p + 1), r.val < i → ∑ m, ξ u m * θ (Sum.inl (r, m)) = 0) ∧
      (∀ r : Fin (q + 1), r.val < j → ∑ l, η u l * θ (Sum.inr (r, l)) = 0)}

include hi hj in
theorem flagBad_null {k : ℕ} (m₀ : Fin (p + 1)) (l₀ : Fin (q + 1))
    (ξ : HChartSpace k → Fin (p + 1) → ℂ) (η : HChartSpace k → Fin (q + 1) → ℂ)
    (hξ : ∀ m, Differentiable ℝ (fun u => ξ u m)) (hη : ∀ l, Differentiable ℝ (fun u => η u l)) :
    (Measure.addHaar : Measure (Par p q)) (flagBad k i j m₀ l₀ ξ η) = 0 := by
  by_cases hij : i + j = k + 1
  · have hcard : Fintype.card (Fin i ⊕ Fin j) = k + 1 := by
      first
        | rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hij]
        | simp [hij]
    let eqv : Fin i ⊕ Fin j ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hcard
    have hnull := pivot_null (fun a : Fin (k + 1) => flagPiv hi hj m₀ l₀ (eqv.symm a))
      ((flagPiv_injective hi hj m₀ l₀).comp eqv.symm.injective)
      (fun u a => flagCoef hi hj (ξ u) (η u) (eqv.symm a))
      (fun a idx => flagCoef_diff hi hj ξ η hξ hη (eqv.symm a) idx)
      (fun u a b hab => flagCoef_off hi hj m₀ l₀ (ξ u) (η u) (eqv.symm a) (eqv.symm b)
        (fun h => hab (eqv.symm.injective h)))
    refine measure_mono_null ?_ hnull
    rintro θ ⟨_, u, hξ0, hη0, hg, hh⟩
    refine ⟨u, fun a => ?_, fun a => ?_⟩
    · show flagCoef hi hj (ξ u) (η u) (eqv.symm a) (flagPiv hi hj m₀ l₀ (eqv.symm a)) ≠ 0
      cases eqv.symm a with
      | inl r =>
        rw [flagCoef_piv_inl]
        exact hξ0
      | inr r =>
        rw [flagCoef_piv_inr]
        exact hη0
    · show ∑ idx, flagCoef hi hj (ξ u) (η u) (eqv.symm a) idx * θ idx = 0
      cases eqv.symm a with
      | inl r =>
        rw [flagCoef_sum_inl]
        exact hg (Fin.castLE hi r) r.isLt
      | inr r =>
        rw [flagCoef_sum_inr]
        exact hh (Fin.castLE hj r) r.isLt
  · exact measure_mono_null (fun θ h => (hij h.1).elim) measure_empty

end Flags

/-! ### Avoidance for the Segre variety -/

section SegreAvoid
variable {p q n : ℕ} (e : Fin (p + 1) × Fin (q + 1) ≃ Fin (n + 1))

/-- **Structured avoidance.** For almost every pair of matrices `(g, h)`, no point `[x ⊗ y]` of
the carrier of a smooth `2k`-chain has the first `i` coordinates of `g x` and the first `j`
coordinates of `h y` all zero, for any split `i + j = k + 1`. -/
theorem ae_avoids_flags {k : ℕ} {c : Chain (2 * k) (HSpace n)} (hc : IsSmoothChain c) :
    ∀ᵐ θ : Par p q ∂Measure.addHaar, GoodFor e c θ := by
  classical
  let ε : HChartSpace k ≃L[ℝ] Param (2 * k) := ContinuousLinearEquiv.ofFinrankEq (by
    simp [HChartSpace, Param, Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm])
  choose G hG hGt using fun s : ↥c.support => hc s.val (Finsupp.mem_support_iff.mp s.property)
  have hGd : ∀ (s : ↥c.support) (ab : Fin (n + 1) × Fin (n + 1)),
      Differentiable ℝ (fun u : HChartSpace k => G s (ε u) ab) := by
    intro s ab u
    exact differentiableAt_pi.mp (((hG s 1).differentiable (by simp)).differentiableAt.comp u
      ε.differentiableAt) ab
  let bad : Set (Par p q) := ⋃ s : ↥c.support, ⋃ i : Fin (p + 2), ⋃ j : Fin (q + 2),
    ⋃ m₀ : Fin (p + 1), ⋃ l₀ : Fin (q + 1),
      flagBad k i.val j.val m₀ l₀
        (fun u m => G s (ε u) (e (m, l₀), e (m₀, l₀)))
        (fun u l => G s (ε u) (e (m₀, l), e (m₀, l₀)))
  have hbad : (Measure.addHaar : Measure (Par p q)) bad = 0 := by
    apply measure_iUnion_null
    intro s
    apply measure_iUnion_null
    intro i
    apply measure_iUnion_null
    intro j
    apply measure_iUnion_null
    intro m₀
    apply measure_iUnion_null
    intro l₀
    have hi' : i.val ≤ p + 1 := by
      have := i.isLt
      omega
    have hj' : j.val ≤ q + 1 := by
      have := j.isLt
      omega
    exact flagBad_null hi' hj' m₀ l₀ _ _
      (fun m => hGd s (e (m, l₀), e (m₀, l₀))) (fun l => hGd s (e (m₀, l), e (m₀, l₀)))
  have hgood : ∀ᵐ θ : Par p q ∂Measure.addHaar, θ ∉ bad := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hbad
  filter_upwards [hgood] with θ hθ
  intro x y hx hy hcar i j hij hi hj hboth
  obtain ⟨s, t, ht⟩ := hcar
  obtain ⟨hbx, hby⟩ := hboth
  obtain ⟨m₀, hm₀⟩ : ∃ m, x m ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨l₀, hl₀⟩ : ∃ l, y l ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  have hz : tens e x y ≠ 0 := tens_ne_zero e hx hy
  have hN := normSum_ne_zero' hz
  let u : HChartSpace k := ε.symm (fun a => t.val a.succ)
  have hεu : ε u = fun a => t.val a.succ := ε.apply_symm_apply _
  have hu : G s (ε u) = projPt (tens e x y) := by
    first
      | rw [hεu, hGt s t, ht]
      | simpa [u, ← ht] using hGt s t
  have hP : ∀ a b : Fin (n + 1), G s (ε u) (a, b) =
      tens e x y a * star (tens e x y b) / (∑ j, tens e x y j * star (tens e x y j)) :=
    fun a b => congrFun hu (a, b)
  have hc0 : tens e x y (e (m₀, l₀)) ≠ 0 := by
    rw [tens_apply]
    exact mul_ne_zero hm₀ hl₀
  have hpiv : G s (ε u) (e (m₀, l₀), e (m₀, l₀)) ≠ 0 := by
    rw [hP]
    exact div_ne_zero (mul_ne_zero hc0 (star_ne_zero.mpr hc0)) hN
  apply hθ
  refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨⟨i, by omega⟩, Set.mem_iUnion.mpr
    ⟨⟨j, by omega⟩, Set.mem_iUnion.mpr ⟨m₀, Set.mem_iUnion.mpr ⟨l₀, ?_⟩⟩⟩⟩⟩
  refine ⟨hij, u, hpiv, hpiv, ?_, ?_⟩
  · intro r hr
    have hrow : ∑ m, θ (Sum.inl (r, m)) * x m = 0 := hbx r hr
    calc ∑ m, G s (ε u) (e (m, l₀), e (m₀, l₀)) * θ (Sum.inl (r, m))
        = ∑ m, (y l₀ * star (tens e x y (e (m₀, l₀))) /
            (∑ j, tens e x y j * star (tens e x y j))) * (θ (Sum.inl (r, m)) * x m) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [hP, tens_apply e x y m l₀]
          ring
      _ = (y l₀ * star (tens e x y (e (m₀, l₀))) /
            (∑ j, tens e x y j * star (tens e x y j))) * ∑ m, θ (Sum.inl (r, m)) * x m :=
          (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hrow, mul_zero]
  · intro r hr
    have hrow : ∑ l, θ (Sum.inr (r, l)) * y l = 0 := hby r hr
    calc ∑ l, G s (ε u) (e (m₀, l), e (m₀, l₀)) * θ (Sum.inr (r, l))
        = ∑ l, (x m₀ * star (tens e x y (e (m₀, l₀))) /
            (∑ j, tens e x y j * star (tens e x y j))) * (θ (Sum.inr (r, l)) * y l) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [hP, tens_apply e x y m₀ l]
          ring
      _ = (x m₀ * star (tens e x y (e (m₀, l₀))) /
            (∑ j, tens e x y j * star (tens e x y j))) * ∑ l, θ (Sum.inr (r, l)) * y l :=
          (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hrow, mul_zero]

/-- A matrix with nonzero determinant has a two-sided inverse for `mv`. -/
theorem mv_inv_of_det_ne_zero {r : ℕ} (A : Fin (r + 1) → Fin (r + 1) → ℂ)
    (hA : (Matrix.of A).det ≠ 0) :
    ∃ A' : Fin (r + 1) → Fin (r + 1) → ℂ,
      (∀ x, mv A' (mv A x) = x) ∧ (∀ x, mv A (mv A' x) = x) := by
  have hu : IsUnit (Matrix.of A).det := isUnit_iff_ne_zero.mpr hA
  refine ⟨fun a b => (Matrix.of A)⁻¹ a b, fun x => ?_, fun x => ?_⟩
  · show Matrix.mulVec (Matrix.of A)⁻¹ (Matrix.mulVec (Matrix.of A) x) = x
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  · show Matrix.mulVec (Matrix.of A) (Matrix.mulVec (Matrix.of A)⁻¹ x) = x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

/-- The parameter `(1, 1)`. -/
def parOne (p q : ℕ) : Par p q :=
  fun idx => Sum.elim
    (fun rm : Fin (p + 1) × Fin (p + 1) => (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) rm.1 rm.2)
    (fun rl : Fin (q + 1) × Fin (q + 1) => (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) rl.1 rl.2)
    idx

/-- A good pair `(g, h)` with both matrices invertible exists. -/
theorem exists_good_invertible {k : ℕ} {c : Chain (2 * k) (HSpace n)} (hc : IsSmoothChain c) :
    ∃ (θ : Par p q) (g' : Fin (p + 1) → Fin (p + 1) → ℂ) (h' : Fin (q + 1) → Fin (q + 1) → ℂ),
      GoodFor e c θ ∧
      (∀ x, mv g' (mv (gOf θ) x) = x) ∧ (∀ x, mv (gOf θ) (mv g' x) = x) ∧
      (∀ y, mv h' (mv (hOf θ) y) = y) ∧ (∀ y, mv (hOf θ) (mv h' y) = y) := by
  have hcg : Continuous (fun θ : Par p q => (Matrix.of (gOf θ)).det) := by
    refine Continuous.matrix_det (A := fun θ : Par p q => Matrix.of (gOf θ))
      (continuous_matrix (fun r m => ?_))
    show Continuous (fun θ : Par p q => θ (Sum.inl (r, m)))
    exact continuous_apply _
  have hch : Continuous (fun θ : Par p q => (Matrix.of (hOf θ)).det) := by
    refine Continuous.matrix_det (A := fun θ : Par p q => Matrix.of (hOf θ))
      (continuous_matrix (fun r l => ?_))
    show Continuous (fun θ : Par p q => θ (Sum.inr (r, l)))
    exact continuous_apply _
  have hOg : IsOpen {θ : Par p q | (Matrix.of (gOf θ)).det ≠ 0} :=
    isOpen_ne_fun hcg continuous_const
  have hOh : IsOpen {θ : Par p q | (Matrix.of (hOf θ)).det ≠ 0} :=
    isOpen_ne_fun hch continuous_const
  have hO : IsOpen ({θ : Par p q | (Matrix.of (gOf θ)).det ≠ 0} ∩
      {θ : Par p q | (Matrix.of (hOf θ)).det ≠ 0}) := hOg.inter hOh
  have hg1 : Matrix.of (gOf (parOne p q)) = 1 := Matrix.ext (fun r m => rfl)
  have hh1 : Matrix.of (hOf (parOne p q)) = 1 := Matrix.ext (fun r l => rfl)
  have hne : ({θ : Par p q | (Matrix.of (gOf θ)).det ≠ 0} ∩
      {θ : Par p q | (Matrix.of (hOf θ)).det ≠ 0}).Nonempty := by
    refine ⟨parOne p q, Set.mem_inter ?_ ?_⟩
    · show (Matrix.of (gOf (parOne p q))).det ≠ 0
      rw [hg1, Matrix.det_one]
      exact one_ne_zero
    · show (Matrix.of (hOf (parOne p q))).det ≠ 0
      rw [hh1, Matrix.det_one]
      exact one_ne_zero
  have hpos := hO.measure_pos (Measure.addHaar : Measure (Par p q)) hne
  have hnull : (Measure.addHaar : Measure (Par p q)) {θ : Par p q | ¬ GoodFor e c θ} = 0 :=
    ae_iff.mp (ae_avoids_flags e hc)
  have hnot : ¬ (({θ : Par p q | (Matrix.of (gOf θ)).det ≠ 0} ∩
      {θ : Par p q | (Matrix.of (hOf θ)).det ≠ 0}) ⊆ {θ : Par p q | ¬ GoodFor e c θ}) :=
    fun hsub => hpos.ne' (measure_mono_null hsub hnull)
  obtain ⟨θ, hθO, hθg⟩ := Set.not_subset.mp hnot
  have hgood : GoodFor e c θ := by
    by_contra h
    exact hθg h
  obtain ⟨g', hga, hgb⟩ := mv_inv_of_det_ne_zero (gOf θ) hθO.1
  obtain ⟨h', hha, hhb⟩ := mv_inv_of_det_ne_zero (hOf θ) hθO.2
  exact ⟨θ, g', h', hgood, hga, hgb, hha, hhb⟩

end SegreAvoid

/-! ## Stage 3 (hodge-segre): Segre algebra, the level `tau`, the homotopy, the small set `Yk` -/

section SegreAlg
variable {p q n : ℕ} (e : Fin (p + 1) × Fin (q + 1) ≃ Fin (n + 1))

/-- The Kronecker product of two matrices, in the coordinates indexed through `e`. -/
def kron (A : Fin (p + 1) → Fin (p + 1) → ℂ) (B : Fin (q + 1) → Fin (q + 1) → ℂ) :
    Fin (n + 1) → Fin (n + 1) → ℂ :=
  fun c c' => A (e.symm c).1 (e.symm c').1 * B (e.symm c).2 (e.symm c').2

/-- L1: `(A ⊗ B)(x ⊗ y) = A x ⊗ B y`. -/
theorem mulV_kron_tens (A : Fin (p + 1) → Fin (p + 1) → ℂ) (B : Fin (q + 1) → Fin (q + 1) → ℂ)
    (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) :
    mulV (kron e A B) (tens e x y) = tens e (mv A x) (mv B y) := by
  funext c
  show ∑ c', A (e.symm c).1 (e.symm c').1 * B (e.symm c).2 (e.symm c').2 *
      (x (e.symm c').1 * y (e.symm c').2) =
    (∑ m, A (e.symm c).1 m * x m) * (∑ l, B (e.symm c).2 l * y l)
  calc ∑ c', A (e.symm c).1 (e.symm c').1 * B (e.symm c).2 (e.symm c').2 *
        (x (e.symm c').1 * y (e.symm c').2)
      = ∑ ml : Fin (p + 1) × Fin (q + 1),
          A (e.symm c).1 ml.1 * B (e.symm c).2 ml.2 * (x ml.1 * y ml.2) :=
        Equiv.sum_comp e.symm (fun ml : Fin (p + 1) × Fin (q + 1) =>
          A (e.symm c).1 ml.1 * B (e.symm c).2 ml.2 * (x ml.1 * y ml.2))
    _ = ∑ m, ∑ l, A (e.symm c).1 m * B (e.symm c).2 l * (x m * y l) :=
        Fintype.sum_prod_type (fun ml : Fin (p + 1) × Fin (q + 1) =>
          A (e.symm c).1 ml.1 * B (e.symm c).2 ml.2 * (x ml.1 * y ml.2))
    _ = ∑ m, ∑ l, (A (e.symm c).1 m * x m) * (B (e.symm c).2 l * y l) :=
        Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun l _ => by ring))
    _ = (∑ m, A (e.symm c).1 m * x m) * (∑ l, B (e.symm c).2 l * y l) :=
        (Finset.sum_mul_sum _ _ _ _).symm

/-- L5: a matrix with a left inverse sends nonzero vectors to nonzero vectors. -/
theorem mv_ne_zero {r : ℕ} {A A' : Fin (r + 1) → Fin (r + 1) → ℂ}
    (hA : ∀ x, mv A' (mv A x) = x) {x : Fin (r + 1) → ℂ} (hx : x ≠ 0) : mv A x ≠ 0 := by
  intro h0
  apply hx
  have h1 := hA x
  rw [h0] at h1
  rw [← h1]
  funext i
  show ∑ m, A' i m * (0 : ℂ) = 0
  exact Finset.sum_eq_zero (fun m _ => mul_zero _)

/-- L11. -/
theorem exists_first {r : ℕ} {x : Fin (r + 1) → ℂ} (hx : x ≠ 0) :
    ∃ i₀ : Fin (r + 1), x i₀ ≠ 0 ∧ ∀ m : Fin (r + 1), m.val < i₀.val → x m = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hne : (Finset.univ.filter (fun i : Fin (r + 1) => x i ≠ 0)).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  refine ⟨(Finset.univ.filter (fun i : Fin (r + 1) => x i ≠ 0)).min' hne,
    (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, ?_⟩
  intro m hm
  by_contra hxm
  have hmem : m ∈ Finset.univ.filter (fun i : Fin (r + 1) => x i ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ m, hxm⟩
  have hle := Finset.min'_le _ m hmem
  exact absurd (Fin.le_def.mp hle) (Nat.not_le.mpr hm)

theorem exists_last {r : ℕ} {x : Fin (r + 1) → ℂ} (hx : x ≠ 0) :
    ∃ i₁ : Fin (r + 1), x i₁ ≠ 0 ∧ ∀ m : Fin (r + 1), i₁.val < m.val → x m = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hne : (Finset.univ.filter (fun i : Fin (r + 1) => x i ≠ 0)).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  refine ⟨(Finset.univ.filter (fun i : Fin (r + 1) => x i ≠ 0)).max' hne,
    (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2, ?_⟩
  intro m hm
  by_contra hxm
  have hmem : m ∈ Finset.univ.filter (fun i : Fin (r + 1) => x i ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ m, hxm⟩
  have hle := Finset.le_max' _ m hmem
  exact absurd (Fin.le_def.mp hle) (Nat.not_le.mpr hm)

theorem normSum_eq_ofReal (w : Fin (n + 1) → ℂ) :
    (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.star_def, Complex.mul_conj]

theorem num_diag_re (M : Fin (n + 1) → Fin (n + 1) → ℂ) (z : Fin (n + 1) → ℂ) (c : Fin (n + 1)) :
    (num M (projPt z) c c).re = Complex.normSq (mulV M z c) / ∑ j, Complex.normSq (z j) := by
  rw [num_projPt_mulV, normSum_eq_ofReal, Complex.star_def, Complex.mul_conj,
    ← Complex.ofReal_div, Complex.ofReal_re]

theorem sum_normSq_pos {ι : Type} [Fintype ι] {w : ι → ℂ} (hw : w ≠ 0) :
    0 < ∑ j, Complex.normSq (w j) := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

theorem ite_normSq_nonneg (c : Prop) [Decidable c] (z : ℂ) :
    0 ≤ (if c then Complex.normSq z else 0) := by
  by_cases h : c
  · exact le_trans (Complex.normSq_nonneg z) (le_of_eq (if_pos h).symm)
  · exact le_of_eq (if_neg h).symm

/-- The clamp to `[0, 1]`. -/
noncomputable def clamp01 (r : ℝ) : ℝ := max 0 (min 1 r)

theorem clamp01_of_ge {r : ℝ} (h : 1 ≤ r) : clamp01 r = 1 := by
  show max 0 (min 1 r) = 1
  rw [min_eq_left h, max_eq_right zero_le_one]

theorem clamp01_of_le {r : ℝ} (h : r ≤ 0) : clamp01 r = 0 := by
  show max 0 (min 1 r) = 0
  exact max_eq_left (le_trans (min_le_right _ _) h)

theorem continuous_clamp01 : Continuous clamp01 := by
  show Continuous (fun r : ℝ => max 0 (min 1 r))
  exact continuous_const.max (continuous_const.min continuous_id)

/-- Rescale the entries of a vector by real factors. -/
noncomputable def sc {r : ℕ} (a : Fin (r + 1) → ℝ) (v : Fin (r + 1) → ℂ) : Fin (r + 1) → ℂ :=
  fun m => ((a m : ℝ) : ℂ) * v m

theorem sc_ne_zero {r : ℕ} (a : Fin (r + 1) → ℝ) (v : Fin (r + 1) → ℂ) (i₀ : Fin (r + 1))
    (ha : a i₀ = 1) (hv : v i₀ ≠ 0) : sc a v ≠ 0 := by
  intro h0
  apply hv
  have h2 : ((a i₀ : ℝ) : ℂ) * v i₀ = 0 := congrFun h0 i₀
  rw [ha, Complex.ofReal_one, one_mul] at h2
  exact h2

theorem sc_one {r : ℕ} (a : Fin (r + 1) → ℝ) (v : Fin (r + 1) → ℂ) (ha : ∀ m, a m = 1) :
    sc a v = v := by
  funext m
  show ((a m : ℝ) : ℂ) * v m = v m
  rw [ha m, Complex.ofReal_one, one_mul]

theorem mulV_sandwich (M N : Fin (n + 1) → Fin (n + 1) → ℂ) (d z : Fin (n + 1) → ℂ) :
    mulV (fun c c' => ∑ c'', M c c'' * d c'' * N c'' c') z =
      mulV M (fun c'' => d c'' * mulV N z c'') := by
  funext c
  show ∑ c', (∑ c'', M c c'' * d c'' * N c'' c') * z c' =
    ∑ c'', M c c'' * (d c'' * ∑ c', N c'' c' * z c')
  calc ∑ c', (∑ c'', M c c'' * d c'' * N c'' c') * z c'
      = ∑ c', ∑ c'', M c c'' * d c'' * N c'' c' * z c' :=
        Finset.sum_congr rfl (fun c' _ => Finset.sum_mul _ _ _)
    _ = ∑ c'', ∑ c', M c c'' * d c'' * N c'' c' * z c' := Finset.sum_comm
    _ = ∑ c'', M c c'' * (d c'' * ∑ c', N c'' c' * z c') :=
        Finset.sum_congr rfl (fun c'' _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun c' _ => by ring))

/-- If `u` vanishes after index `i₁` and `v` after `j₁`, the anti-diagonal sum of `u ⊗ v` through
`(i₁, j₁)` is the single term `u i₁ * v j₁`. -/
theorem diag_sum_last {u : Fin (p + 1) → ℂ} {v : Fin (q + 1) → ℂ} (i₁ : Fin (p + 1))
    (j₁ : Fin (q + 1)) (hu : ∀ m : Fin (p + 1), i₁.val < m.val → u m = 0)
    (hv : ∀ l : Fin (q + 1), j₁.val < l.val → v l = 0) :
    ∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      (if i.val + j.val = i₁.val + j₁.val then u i * v j else 0) = u i₁ * v j₁ := by
  have claim : ∀ (i : Fin (p + 1)) (j : Fin (q + 1)), (i ≠ i₁ ∨ j ≠ j₁) →
      (if i.val + j.val = i₁.val + j₁.val then u i * v j else 0) = 0 := by
    intro i j hne
    by_cases hc : i.val + j.val = i₁.val + j₁.val
    · rw [if_pos hc]
      by_cases hi : i₁.val < i.val
      · rw [hu i hi, zero_mul]
      · by_cases hj : j₁.val < j.val
        · rw [hv j hj, mul_zero]
        · exfalso
          have hi' : i.val = i₁.val := by omega
          have hj' : j.val = j₁.val := by omega
          rcases hne with h | h
          · exact h (Fin.ext hi')
          · exact h (Fin.ext hj')
    · rw [if_neg hc]
  have e1 : ∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      (if i.val + j.val = i₁.val + j₁.val then u i * v j else 0) =
      ∑ j : Fin (q + 1), (if i₁.val + j.val = i₁.val + j₁.val then u i₁ * v j else 0) :=
    Finset.sum_eq_single i₁
      (fun i _ hi => Finset.sum_eq_zero (fun j _ => claim i j (Or.inl hi)))
      (fun h => absurd (Finset.mem_univ _) h)
  have e2 : ∑ j : Fin (q + 1), (if i₁.val + j.val = i₁.val + j₁.val then u i₁ * v j else 0) =
      (if i₁.val + j₁.val = i₁.val + j₁.val then u i₁ * v j₁ else 0) :=
    Finset.sum_eq_single j₁ (fun j _ hj => claim i₁ j (Or.inr hj))
      (fun h => absurd (Finset.mem_univ _) h)
  rw [e1, e2, if_pos rfl]

/-- A nonzero vector all of whose 2×2 minors (in the `e` coordinates) vanish is a Segre product. -/
theorem tens_of_minors (z : Fin (n + 1) → ℂ) (hz : z ≠ 0)
    (hmin : ∀ (m m' : Fin (p + 1)) (l l' : Fin (q + 1)),
      z (e (m, l)) * z (e (m', l')) = z (e (m, l')) * z (e (m', l))) :
    ∃ (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ), x ≠ 0 ∧ y ≠ 0 ∧ tens e x y = z := by
  obtain ⟨c₀, hc₀⟩ : ∃ c, z c ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨m₀, l₀, h0⟩ : ∃ (m₀ : Fin (p + 1)) (l₀ : Fin (q + 1)), z (e (m₀, l₀)) ≠ 0 := by
    refine ⟨(e.symm c₀).1, (e.symm c₀).2, ?_⟩
    show z (e (e.symm c₀)) ≠ 0
    rw [Equiv.apply_symm_apply]
    exact hc₀
  refine ⟨fun m => z (e (m, l₀)), fun l => z (e (m₀, l)) / z (e (m₀, l₀)), ?_, ?_, ?_⟩
  · intro hx
    exact h0 (congrFun hx m₀)
  · intro hy
    have h1 : z (e (m₀, l₀)) / z (e (m₀, l₀)) = 0 := congrFun hy l₀
    rw [div_self h0] at h1
    exact one_ne_zero h1
  · funext c
    show z (e ((e.symm c).1, l₀)) * (z (e (m₀, (e.symm c).2)) / z (e (m₀, l₀))) = z c
    have h := hmin (e.symm c).1 m₀ (e.symm c).2 l₀
    have hc : z (e ((e.symm c).1, (e.symm c).2)) = z c := by
      show z (e (e.symm c)) = z c
      rw [Equiv.apply_symm_apply]
    rw [← mul_div_assoc, ← h, mul_div_assoc, div_self h0, mul_one]
    exact hc

/-! ### Functions of the projector, for fixed matrices `A`, `B` and degree `k` -/

variable (A : Fin (p + 1) → Fin (p + 1) → ℂ) (B : Fin (q + 1) → Fin (q + 1) → ℂ) (k : ℕ)

/-- Diagonal entry of `(A ⊗ B) P (A ⊗ B)^*`: for `P = [x ⊗ y]` it is `|A x|²_m |B y|²_l / N`. -/
noncomputable def dg (P : HSpace n) (c : Fin (n + 1)) : ℝ := (num (kron e A B) P c c).re

noncomputable def Ut (i : ℕ) (P : HSpace n) : ℝ :=
  ∑ m : Fin (p + 1), ∑ l : Fin (q + 1), if m.val ≤ i then dg e A B P (e (m, l)) else 0

noncomputable def Vt (j : ℕ) (P : HSpace n) : ℝ :=
  ∑ m : Fin (p + 1), ∑ l : Fin (q + 1), if l.val ≤ j then dg e A B P (e (m, l)) else 0

noncomputable def wt (i : ℕ) (P : HSpace n) : ℝ := Ut e A B i P * Vt e A B (k - i) P

noncomputable def St (P : HSpace n) : ℝ := ∑ i ∈ Finset.range (k + 1), wt e A B k i P

/-- The continuous level. -/
noncomputable def tau (P : HSpace n) : ℝ :=
  (∑ i ∈ Finset.range (k + 1), (i : ℝ) * wt e A B k i P) / St e A B k P

noncomputable def phi (m : Fin (p + 1)) (P : HSpace n) : ℝ :=
  clamp01 (2 * (tau e A B k P - (m.val : ℝ)) + 1)

noncomputable def psi (l : Fin (q + 1)) (P : HSpace n) : ℝ :=
  clamp01 (2 * ((k : ℝ) - tau e A B k P - (l.val : ℝ)) + 1)

/-- The domain of the homotopy. -/
def Wset : Set (HSpace n) := {P | P ∈ Segre e ∧ St e A B k P ≠ 0}

/-- The target: the union of the `P^i × P^j`, `i + j = k`, in the coordinates `A x`, `B y`. -/
def Yk : Set (HSpace n) :=
  {P | ∃ (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ), x ≠ 0 ∧ y ≠ 0 ∧ projPt (tens e x y) = P ∧
    ∀ (i : Fin (p + 1)) (j : Fin (q + 1)), k < i.val + j.val → mv A x i * mv B y j = 0}

/-- L6. -/
theorem dg_tens (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) (m : Fin (p + 1)) (l : Fin (q + 1)) :
    dg e A B (projPt (tens e x y)) (e (m, l)) =
      Complex.normSq (mv A x m) * Complex.normSq (mv B y l) /
        ∑ c, Complex.normSq (tens e x y c) := by
  show (num (kron e A B) (projPt (tens e x y)) (e (m, l)) (e (m, l))).re = _
  rw [num_diag_re, mulV_kron_tens, tens_apply, Complex.normSq_mul]

/-- L7. -/
theorem Ut_tens (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) (i : ℕ) :
    Ut e A B i (projPt (tens e x y)) =
      (∑ m : Fin (p + 1), if m.val ≤ i then Complex.normSq (mv A x m) else 0) *
        (∑ l : Fin (q + 1), Complex.normSq (mv B y l)) / ∑ c, Complex.normSq (tens e x y c) := by
  show (∑ m : Fin (p + 1), ∑ l : Fin (q + 1),
    if m.val ≤ i then dg e A B (projPt (tens e x y)) (e (m, l)) else 0) = _
  rw [Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [dg_tens]
  by_cases hm : m.val ≤ i
  · simp only [if_pos hm]
  · simp only [if_neg hm, zero_mul, zero_div]

theorem Vt_tens (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) (j : ℕ) :
    Vt e A B j (projPt (tens e x y)) =
      (∑ m : Fin (p + 1), Complex.normSq (mv A x m)) *
        (∑ l : Fin (q + 1), if l.val ≤ j then Complex.normSq (mv B y l) else 0) /
          ∑ c, Complex.normSq (tens e x y c) := by
  show (∑ m : Fin (p + 1), ∑ l : Fin (q + 1),
    if l.val ≤ j then dg e A B (projPt (tens e x y)) (e (m, l)) else 0) = _
  rw [Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [dg_tens]
  by_cases hl : l.val ≤ j
  · simp only [if_pos hl]
  · simp only [if_neg hl, mul_zero, zero_div]

theorem Ut_nonneg (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) (i : ℕ) :
    0 ≤ Ut e A B i (projPt (tens e x y)) := by
  rw [Ut_tens]
  exact div_nonneg (mul_nonneg (Finset.sum_nonneg (fun m _ => ite_normSq_nonneg _ _))
    (Finset.sum_nonneg (fun l _ => Complex.normSq_nonneg _)))
    (Finset.sum_nonneg (fun c _ => Complex.normSq_nonneg _))

theorem Vt_nonneg (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) (j : ℕ) :
    0 ≤ Vt e A B j (projPt (tens e x y)) := by
  rw [Vt_tens]
  exact div_nonneg (mul_nonneg (Finset.sum_nonneg (fun m _ => Complex.normSq_nonneg _))
    (Finset.sum_nonneg (fun l _ => ite_normSq_nonneg _ _)))
    (Finset.sum_nonneg (fun c _ => Complex.normSq_nonneg _))

theorem Ut_eq_zero (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) (i : ℕ)
    (hz : ∀ m : Fin (p + 1), m.val ≤ i → mv A x m = 0) :
    Ut e A B i (projPt (tens e x y)) = 0 := by
  rw [Ut_tens]
  have h0 : (∑ m : Fin (p + 1), if m.val ≤ i then Complex.normSq (mv A x m) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun m _ => ?_)
    by_cases hm : m.val ≤ i
    · rw [if_pos hm, hz m hm, Complex.normSq_zero]
    · rw [if_neg hm]
  rw [h0, zero_mul, zero_div]

theorem Vt_eq_zero (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) (j : ℕ)
    (hz : ∀ l : Fin (q + 1), l.val ≤ j → mv B y l = 0) :
    Vt e A B j (projPt (tens e x y)) = 0 := by
  rw [Vt_tens]
  have h0 : (∑ l : Fin (q + 1), if l.val ≤ j then Complex.normSq (mv B y l) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun l _ => ?_)
    by_cases hl : l.val ≤ j
    · rw [if_pos hl, hz l hl, Complex.normSq_zero]
    · rw [if_neg hl]
  rw [h0, mul_zero, zero_div]

theorem Ut_pos (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) (hz : tens e x y ≠ 0)
    (hy' : mv B y ≠ 0) {i : ℕ} {m : Fin (p + 1)} (hm : m.val ≤ i) (hxm : mv A x m ≠ 0) :
    0 < Ut e A B i (projPt (tens e x y)) := by
  rw [Ut_tens]
  refine div_pos (mul_pos ?_ (sum_normSq_pos hy')) (sum_normSq_pos hz)
  refine Finset.sum_pos' (fun m' _ => ite_normSq_nonneg _ _) ⟨m, Finset.mem_univ _, ?_⟩
  rw [if_pos hm]
  exact Complex.normSq_pos.mpr hxm

theorem Vt_pos (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) (hz : tens e x y ≠ 0)
    (hx' : mv A x ≠ 0) {j : ℕ} {l : Fin (q + 1)} (hl : l.val ≤ j) (hyl : mv B y l ≠ 0) :
    0 < Vt e A B j (projPt (tens e x y)) := by
  rw [Vt_tens]
  refine div_pos (mul_pos (sum_normSq_pos hx') ?_) (sum_normSq_pos hz)
  refine Finset.sum_pos' (fun l' _ => ite_normSq_nonneg _ _) ⟨l, Finset.mem_univ _, ?_⟩
  rw [if_pos hl]
  exact Complex.normSq_pos.mpr hyl

theorem wt_nonneg (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) (i : ℕ) :
    0 ≤ wt e A B k i (projPt (tens e x y)) :=
  mul_nonneg (Ut_nonneg e A B x y i) (Vt_nonneg e A B x y (k - i))

/-- (M1): if the first nonzero indices `i₀`, `j₀` of `A x`, `B y` have `i₀ + j₀ ≤ k`, the point
is in the domain of the homotopy. -/
theorem St_pos_of_first (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hx' : mv A x ≠ 0) (hy' : mv B y ≠ 0) (i₀ : Fin (p + 1)) (j₀ : Fin (q + 1))
    (hi₀ : mv A x i₀ ≠ 0) (hj₀ : mv B y j₀ ≠ 0) (hle : i₀.val + j₀.val ≤ k) :
    0 < St e A B k (projPt (tens e x y)) := by
  have hz := tens_ne_zero e hx hy
  have hU : 0 < Ut e A B i₀.val (projPt (tens e x y)) :=
    Ut_pos e A B x y hz hy' (i := i₀.val) (m := i₀) (le_refl _) hi₀
  have hjk : j₀.val ≤ k - i₀.val := by omega
  have hV : 0 < Vt e A B (k - i₀.val) (projPt (tens e x y)) :=
    Vt_pos e A B x y hz hx' (j := k - i₀.val) (l := j₀) hjk hj₀
  have hw : 0 < wt e A B k i₀.val (projPt (tens e x y)) := mul_pos hU hV
  have hmem : i₀.val ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hle2 : wt e A B k i₀.val (projPt (tens e x y)) ≤
      ∑ i ∈ Finset.range (k + 1), wt e A B k i (projPt (tens e x y)) :=
    Finset.single_le_sum (fun i _ => wt_nonneg e A B k x y i) hmem
  exact lt_of_lt_of_le hw hle2

theorem St_pos' {P : HSpace n} (hnn : ∀ i, 0 ≤ wt e A B k i P) (hS : St e A B k P ≠ 0) :
    0 < St e A B k P := by
  have h0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), wt e A B k i P :=
    Finset.sum_nonneg (fun i _ => hnn i)
  exact lt_of_le_of_ne h0 (Ne.symm hS)

/-- L9 (M2, lower bound). -/
theorem tau_ge {P : HSpace n} (hnn : ∀ i, 0 ≤ wt e A B k i P) (hS : St e A B k P ≠ 0) (i₀ : ℕ)
    (hU : ∀ i, i < i₀ → Ut e A B i P = 0) : (i₀ : ℝ) ≤ tau e A B k P := by
  have hSpos := St_pos' e A B k hnn hS
  show (i₀ : ℝ) ≤ (∑ i ∈ Finset.range (k + 1), (i : ℝ) * wt e A B k i P) / St e A B k P
  rw [le_div_iff₀ hSpos]
  show (i₀ : ℝ) * ∑ i ∈ Finset.range (k + 1), wt e A B k i P ≤
    ∑ i ∈ Finset.range (k + 1), (i : ℝ) * wt e A B k i P
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  by_cases hi : i < i₀
  · have hw : wt e A B k i P = 0 := by
      show Ut e A B i P * Vt e A B (k - i) P = 0
      rw [hU i hi, zero_mul]
    simp only [hw, mul_zero, le_refl]
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_not_lt hi)) (hnn i)

/-- L10 (M2, upper bound). -/
theorem tau_le {P : HSpace n} (hnn : ∀ i, 0 ≤ wt e A B k i P) (hS : St e A B k P ≠ 0) (j₀ : ℕ)
    (hV : ∀ j, j < j₀ → Vt e A B j P = 0) : tau e A B k P ≤ (k : ℝ) - (j₀ : ℝ) := by
  have hSpos := St_pos' e A B k hnn hS
  show (∑ i ∈ Finset.range (k + 1), (i : ℝ) * wt e A B k i P) / St e A B k P ≤
    (k : ℝ) - (j₀ : ℝ)
  rw [div_le_iff₀ hSpos]
  show ∑ i ∈ Finset.range (k + 1), (i : ℝ) * wt e A B k i P ≤
    ((k : ℝ) - (j₀ : ℝ)) * ∑ i ∈ Finset.range (k + 1), wt e A B k i P
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hik : i < k + 1 := Finset.mem_range.mp hi
  by_cases hj : k - i < j₀
  · have hw : wt e A B k i P = 0 := by
      show Ut e A B i P * Vt e A B (k - i) P = 0
      rw [hV (k - i) hj, mul_zero]
    simp only [hw, mul_zero, le_refl]
  · have h1 : i + j₀ ≤ k := by omega
    have h2 : (i : ℝ) + (j₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    have h3 : (i : ℝ) ≤ (k : ℝ) - (j₀ : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right h3 (hnn i)

theorem phi_eq_one {P : HSpace n} (m : Fin (p + 1)) (h : (m.val : ℝ) ≤ tau e A B k P) :
    phi e A B k m P = 1 := by
  show clamp01 (2 * (tau e A B k P - (m.val : ℝ)) + 1) = 1
  exact clamp01_of_ge (by linarith)

theorem psi_eq_one {P : HSpace n} (l : Fin (q + 1))
    (h : tau e A B k P ≤ (k : ℝ) - (l.val : ℝ)) : psi e A B k l P = 1 := by
  show clamp01 (2 * ((k : ℝ) - tau e A B k P - (l.val : ℝ)) + 1) = 1
  exact clamp01_of_ge (by linarith)

/-- L13: the landing inequality (clamp slope 2). No hypothesis on `P`. -/
theorem phi_psi_zero (P : HSpace n) (m : Fin (p + 1)) (l : Fin (q + 1))
    (hml : k < m.val + l.val) : phi e A B k m P * psi e A B k l P = 0 := by
  by_contra hne
  have h1 : phi e A B k m P ≠ 0 := fun h => hne (by rw [h, zero_mul])
  have h2 : psi e A B k l P ≠ 0 := fun h => hne (by rw [h, mul_zero])
  have h3 : 0 < 2 * (tau e A B k P - (m.val : ℝ)) + 1 := by
    by_contra hle
    exact h1 (clamp01_of_le (not_lt.mp hle))
  have h4 : 0 < 2 * ((k : ℝ) - tau e A B k P - (l.val : ℝ)) + 1 := by
    by_contra hle
    exact h2 (clamp01_of_le (not_lt.mp hle))
  have h5 : (k : ℝ) + 1 ≤ (m.val : ℝ) + (l.val : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hml
  linarith

/-! ### The homotopy matrices -/

noncomputable def aco (t : ℝ) (P : HSpace n) : Fin (p + 1) → ℝ :=
  fun m => 1 - t + t * phi e A B k m P

noncomputable def bco (t : ℝ) (P : HSpace n) : Fin (q + 1) → ℝ :=
  fun l => 1 - t + t * psi e A B k l P

noncomputable def dco (t : ℝ) (P : HSpace n) (c : Fin (n + 1)) : ℝ :=
  aco e A B k t P (e.symm c).1 * bco e A B k t P (e.symm c).2

/-- `(A' ⊗ B') · diag(dco) · (A ⊗ B)`. -/
noncomputable def BmatS (A' : Fin (p + 1) → Fin (p + 1) → ℂ) (B' : Fin (q + 1) → Fin (q + 1) → ℂ)
    (t : ℝ) (P : HSpace n) : Fin (n + 1) → Fin (n + 1) → ℂ :=
  fun c c' => ∑ c'', kron e A' B' c c'' * ((dco e A B k t P c'' : ℝ) : ℂ) * kron e A B c'' c'

noncomputable def Bfam (A' : Fin (p + 1) → Fin (p + 1) → ℂ) (B' : Fin (q + 1) → Fin (q + 1) → ℂ)
    (pr : ↥unitInterval × ↥(Wset e A B k)) : Fin (n + 1) → Fin (n + 1) → ℂ :=
  BmatS e A B k A' B' (pr.1 : ℝ) (pr.2 : HSpace n)

/-- L14. -/
theorem mulV_BmatS_tens (A' : Fin (p + 1) → Fin (p + 1) → ℂ) (B' : Fin (q + 1) → Fin (q + 1) → ℂ)
    (t : ℝ) (P : HSpace n) (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) :
    mulV (BmatS e A B k A' B' t P) (tens e x y) =
      tens e (mv A' (sc (aco e A B k t P) (mv A x))) (mv B' (sc (bco e A B k t P) (mv B y))) := by
  have h1 : mulV (BmatS e A B k A' B' t P) (tens e x y) =
      mulV (kron e A' B') (fun c'' => ((dco e A B k t P c'' : ℝ) : ℂ) *
        mulV (kron e A B) (tens e x y) c'') :=
    mulV_sandwich (kron e A' B') (kron e A B) (fun c'' => ((dco e A B k t P c'' : ℝ) : ℂ))
      (tens e x y)
  have h2 : (fun c'' => ((dco e A B k t P c'' : ℝ) : ℂ) * mulV (kron e A B) (tens e x y) c'') =
      tens e (sc (aco e A B k t P) (mv A x)) (sc (bco e A B k t P) (mv B y)) := by
    funext c''
    rw [mulV_kron_tens]
    show ((aco e A B k t P (e.symm c'').1 * bco e A B k t P (e.symm c'').2 : ℝ) : ℂ) *
        (mv A x (e.symm c'').1 * mv B y (e.symm c'').2) =
      ((aco e A B k t P (e.symm c'').1 : ℝ) : ℂ) * mv A x (e.symm c'').1 *
        (((bco e A B k t P (e.symm c'').2 : ℝ) : ℂ) * mv B y (e.symm c'').2)
    rw [Complex.ofReal_mul]
    ring
  rw [h1, h2, mulV_kron_tens]

/-- L15: the lifting hypothesis of `family_core` for the Segre homotopy. -/
theorem segre_hlift (A' : Fin (p + 1) → Fin (p + 1) → ℂ) (B' : Fin (q + 1) → Fin (q + 1) → ℂ)
    (hA1 : ∀ x, mv A' (mv A x) = x) (hA2 : ∀ x, mv A (mv A' x) = x)
    (hB1 : ∀ y, mv B' (mv B y) = y) (hB2 : ∀ y, mv B (mv B' y) = y)
    (P : ↥(Wset e A B k)) :
    ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = (P : HSpace n) ∧
      (∀ t : ↥unitInterval, mulV (Bfam e A B k A' B' (t, P)) z ≠ 0 ∧
        projPt (mulV (Bfam e A B k A' B' (t, P)) z) ∈ Segre e) ∧
      projPt (mulV (Bfam e A B k A' B' (0, P)) z) = projPt z ∧
      projPt (mulV (Bfam e A B k A' B' (1, P)) z) ∈ Yk e A B k := by
  obtain ⟨Pv, ⟨x, y, hx, hy, rfl⟩, hS⟩ := P
  have hx' : mv A x ≠ 0 := mv_ne_zero hA1 hx
  have hy' : mv B y ≠ 0 := mv_ne_zero hB1 hy
  obtain ⟨i₀, hi₀, hi₀first⟩ := exists_first hx'
  obtain ⟨j₀, hj₀, hj₀first⟩ := exists_first hy'
  have hnn : ∀ i, 0 ≤ wt e A B k i (projPt (tens e x y)) := fun i => wt_nonneg e A B k x y i
  have hτ1 : (i₀.val : ℝ) ≤ tau e A B k (projPt (tens e x y)) :=
    tau_ge e A B k hnn hS i₀.val (fun i hi => Ut_eq_zero e A B x y i
      (fun m hm => hi₀first m (lt_of_le_of_lt hm hi)))
  have hτ2 : tau e A B k (projPt (tens e x y)) ≤ (k : ℝ) - (j₀.val : ℝ) :=
    tau_le e A B k hnn hS j₀.val (fun j hj => Vt_eq_zero e A B x y j
      (fun l hl => hj₀first l (lt_of_le_of_lt hl hj)))
  have hphi : phi e A B k i₀ (projPt (tens e x y)) = 1 := phi_eq_one e A B k i₀ hτ1
  have hpsi : psi e A B k j₀ (projPt (tens e x y)) = 1 := psi_eq_one e A B k j₀ hτ2
  have ha1 : ∀ t : ℝ, aco e A B k t (projPt (tens e x y)) i₀ = 1 := by
    intro t
    show 1 - t + t * phi e A B k i₀ (projPt (tens e x y)) = 1
    rw [hphi, mul_one, sub_add_cancel]
  have hb1 : ∀ t : ℝ, bco e A B k t (projPt (tens e x y)) j₀ = 1 := by
    intro t
    show 1 - t + t * psi e A B k j₀ (projPt (tens e x y)) = 1
    rw [hpsi, mul_one, sub_add_cancel]
  have hu : ∀ t : ℝ, mv A' (sc (aco e A B k t (projPt (tens e x y))) (mv A x)) ≠ 0 :=
    fun t => mv_ne_zero hA2 (sc_ne_zero _ _ i₀ (ha1 t) hi₀)
  have hv : ∀ t : ℝ, mv B' (sc (bco e A B k t (projPt (tens e x y))) (mv B y)) ≠ 0 :=
    fun t => mv_ne_zero hB2 (sc_ne_zero _ _ j₀ (hb1 t) hj₀)
  have hform : ∀ t : ℝ, mulV (BmatS e A B k A' B' t (projPt (tens e x y))) (tens e x y) =
      tens e (mv A' (sc (aco e A B k t (projPt (tens e x y))) (mv A x)))
        (mv B' (sc (bco e A B k t (projPt (tens e x y))) (mv B y))) :=
    fun t => mulV_BmatS_tens e A B k A' B' t (projPt (tens e x y)) x y
  refine ⟨tens e x y, tens_ne_zero e hx hy, rfl, ?_, ?_, ?_⟩
  · intro t
    show mulV (BmatS e A B k A' B' (t : ℝ) (projPt (tens e x y))) (tens e x y) ≠ 0 ∧
      projPt (mulV (BmatS e A B k A' B' (t : ℝ) (projPt (tens e x y))) (tens e x y)) ∈ Segre e
    rw [hform]
    exact ⟨tens_ne_zero e (hu (t : ℝ)) (hv (t : ℝ)), ⟨_, _, hu (t : ℝ), hv (t : ℝ), rfl⟩⟩
  · show projPt (mulV (BmatS e A B k A' B' (0 : ℝ) (projPt (tens e x y))) (tens e x y)) =
      projPt (tens e x y)
    have ha0 : sc (aco e A B k 0 (projPt (tens e x y))) (mv A x) = mv A x :=
      sc_one _ _ (fun m => by
        show 1 - (0 : ℝ) + 0 * phi e A B k m (projPt (tens e x y)) = 1
        rw [zero_mul, add_zero, sub_zero])
    have hb0 : sc (bco e A B k 0 (projPt (tens e x y))) (mv B y) = mv B y :=
      sc_one _ _ (fun l => by
        show 1 - (0 : ℝ) + 0 * psi e A B k l (projPt (tens e x y)) = 1
        rw [zero_mul, add_zero, sub_zero])
    rw [hform, ha0, hb0, hA1, hB1]
  · show projPt (mulV (BmatS e A B k A' B' (1 : ℝ) (projPt (tens e x y))) (tens e x y)) ∈
      Yk e A B k
    rw [hform]
    refine ⟨_, _, hu 1, hv 1, rfl, ?_⟩
    intro i j hij
    rw [hA2, hB2]
    show ((aco e A B k 1 (projPt (tens e x y)) i : ℝ) : ℂ) * mv A x i *
      (((bco e A B k 1 (projPt (tens e x y)) j : ℝ) : ℂ) * mv B y j) = 0
    have hz : aco e A B k 1 (projPt (tens e x y)) i * bco e A B k 1 (projPt (tens e x y)) j = 0 := by
      show (1 - (1 : ℝ) + 1 * phi e A B k i (projPt (tens e x y))) *
        (1 - (1 : ℝ) + 1 * psi e A B k j (projPt (tens e x y))) = 0
      simp only [sub_self, zero_add, one_mul]
      exact phi_psi_zero e A B k (projPt (tens e x y)) i j hij
    calc ((aco e A B k 1 (projPt (tens e x y)) i : ℝ) : ℂ) * mv A x i *
          (((bco e A B k 1 (projPt (tens e x y)) j : ℝ) : ℂ) * mv B y j)
        = ((aco e A B k 1 (projPt (tens e x y)) i * bco e A B k 1 (projPt (tens e x y)) j : ℝ) : ℂ) *
            (mv A x i * mv B y j) := by
          rw [Complex.ofReal_mul]
          ring
      _ = 0 := by rw [hz, Complex.ofReal_zero, zero_mul]

/-! ### Continuity (L8, L16) -/

theorem continuous_dg (c : Fin (n + 1)) : Continuous (fun P : HSpace n => dg e A B P c) :=
  Complex.continuous_re.comp (continuous_num_family (fun _ : HSpace n => kron e A B)
    continuous_const (fun P : HSpace n => P) continuous_id c c)

theorem continuous_Ut (i : ℕ) : Continuous (fun P : HSpace n => Ut e A B i P) := by
  show Continuous (fun P : HSpace n => ∑ m : Fin (p + 1), ∑ l : Fin (q + 1),
    if m.val ≤ i then dg e A B P (e (m, l)) else 0)
  refine continuous_finsetSum _ (fun m _ => continuous_finsetSum _ (fun l _ => ?_))
  by_cases hm : m.val ≤ i
  · simp only [if_pos hm]
    exact continuous_dg e A B (e (m, l))
  · simp only [if_neg hm]
    exact continuous_const

theorem continuous_Vt (j : ℕ) : Continuous (fun P : HSpace n => Vt e A B j P) := by
  show Continuous (fun P : HSpace n => ∑ m : Fin (p + 1), ∑ l : Fin (q + 1),
    if l.val ≤ j then dg e A B P (e (m, l)) else 0)
  refine continuous_finsetSum _ (fun m _ => continuous_finsetSum _ (fun l _ => ?_))
  by_cases hl : l.val ≤ j
  · simp only [if_pos hl]
    exact continuous_dg e A B (e (m, l))
  · simp only [if_neg hl]
    exact continuous_const

theorem continuous_wt (i : ℕ) : Continuous (fun P : HSpace n => wt e A B k i P) := by
  show Continuous (fun P : HSpace n => Ut e A B i P * Vt e A B (k - i) P)
  exact (continuous_Ut e A B i).mul (continuous_Vt e A B (k - i))

theorem continuous_St : Continuous (fun P : HSpace n => St e A B k P) := by
  show Continuous (fun P : HSpace n => ∑ i ∈ Finset.range (k + 1), wt e A B k i P)
  exact continuous_finsetSum _ (fun i _ => continuous_wt e A B k i)

theorem continuous_tau_sub :
    Continuous (fun P : ↥(Wset e A B k) => tau e A B k (P : HSpace n)) := by
  show Continuous (fun P : ↥(Wset e A B k) =>
    (∑ i ∈ Finset.range (k + 1), (i : ℝ) * wt e A B k i (P : HSpace n)) /
      St e A B k (P : HSpace n))
  have h1 : Continuous (fun P : HSpace n =>
      ∑ i ∈ Finset.range (k + 1), (i : ℝ) * wt e A B k i P) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_wt e A B k i))
  exact Continuous.div (h1.comp continuous_subtype_val)
    ((continuous_St e A B k).comp continuous_subtype_val) (fun P => P.property.2)

theorem continuous_phi_sub (m : Fin (p + 1)) :
    Continuous (fun P : ↥(Wset e A B k) => phi e A B k m (P : HSpace n)) := by
  show Continuous (fun P : ↥(Wset e A B k) =>
    clamp01 (2 * (tau e A B k (P : HSpace n) - (m.val : ℝ)) + 1))
  exact continuous_clamp01.comp ((continuous_const.mul
    ((continuous_tau_sub e A B k).sub continuous_const)).add continuous_const)

theorem continuous_psi_sub (l : Fin (q + 1)) :
    Continuous (fun P : ↥(Wset e A B k) => psi e A B k l (P : HSpace n)) := by
  show Continuous (fun P : ↥(Wset e A B k) =>
    clamp01 (2 * ((k : ℝ) - tau e A B k (P : HSpace n) - (l.val : ℝ)) + 1))
  exact continuous_clamp01.comp ((continuous_const.mul
    ((continuous_const.sub (continuous_tau_sub e A B k)).sub continuous_const)).add
      continuous_const)

/-- L16. -/
theorem continuous_Bfam (A' : Fin (p + 1) → Fin (p + 1) → ℂ)
    (B' : Fin (q + 1) → Fin (q + 1) → ℂ) : Continuous (Bfam e A B k A' B') := by
  have ht : Continuous (fun pr : ↥unitInterval × ↥(Wset e A B k) => (pr.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ha : ∀ m : Fin (p + 1), Continuous (fun pr : ↥unitInterval × ↥(Wset e A B k) =>
      aco e A B k (pr.1 : ℝ) (pr.2 : HSpace n) m) := by
    intro m
    show Continuous (fun pr : ↥unitInterval × ↥(Wset e A B k) =>
      1 - (pr.1 : ℝ) + (pr.1 : ℝ) * phi e A B k m (pr.2 : HSpace n))
    exact (continuous_const.sub ht).add
      (ht.mul ((continuous_phi_sub e A B k m).comp continuous_snd))
  have hb : ∀ l : Fin (q + 1), Continuous (fun pr : ↥unitInterval × ↥(Wset e A B k) =>
      bco e A B k (pr.1 : ℝ) (pr.2 : HSpace n) l) := by
    intro l
    show Continuous (fun pr : ↥unitInterval × ↥(Wset e A B k) =>
      1 - (pr.1 : ℝ) + (pr.1 : ℝ) * psi e A B k l (pr.2 : HSpace n))
    exact (continuous_const.sub ht).add
      (ht.mul ((continuous_psi_sub e A B k l).comp continuous_snd))
  have hd : ∀ c : Fin (n + 1), Continuous (fun pr : ↥unitInterval × ↥(Wset e A B k) =>
      ((dco e A B k (pr.1 : ℝ) (pr.2 : HSpace n) c : ℝ) : ℂ)) := by
    intro c
    show Continuous (fun pr : ↥unitInterval × ↥(Wset e A B k) =>
      ((aco e A B k (pr.1 : ℝ) (pr.2 : HSpace n) (e.symm c).1 *
        bco e A B k (pr.1 : ℝ) (pr.2 : HSpace n) (e.symm c).2 : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp ((ha _).mul (hb _))
  refine continuous_pi (fun c => continuous_pi (fun c' => ?_))
  show Continuous (fun pr : ↥unitInterval × ↥(Wset e A B k) =>
    ∑ c'', kron e A' B' c c'' * ((dco e A B k (pr.1 : ℝ) (pr.2 : HSpace n) c'' : ℝ) : ℂ) *
      kron e A B c'' c')
  exact continuous_finsetSum _ (fun c'' _ => (continuous_const.mul (hd c'')).mul continuous_const)

/-! ### `Yk` is small -/

theorem Yk_subset : Yk e A B k ⊆ Segre e := by
  rintro P ⟨x, y, hx, hy, hP, _⟩
  exact ⟨x, y, hx, hy, hP⟩

/-- The 2×2 minors: equations of the Segre variety. -/
noncomputable def minorP (m m' : Fin (p + 1)) (l l' : Fin (q + 1)) :
    MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.X (e (m, l)) * MvPolynomial.X (e (m', l')) -
    MvPolynomial.X (e (m, l')) * MvPolynomial.X (e (m', l))

/-- The linear form "entry `(i, j)` of `(A ⊗ B) z`". -/
noncomputable def linP (i : Fin (p + 1)) (j : Fin (q + 1)) : MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ c, MvPolynomial.C (kron e A B (e (i, j)) c) * MvPolynomial.X c

theorem eval_minorP (z : Fin (n + 1) → ℂ) (m m' : Fin (p + 1)) (l l' : Fin (q + 1)) :
    MvPolynomial.eval z (minorP e m m' l l') =
      z (e (m, l)) * z (e (m', l')) - z (e (m, l')) * z (e (m', l)) := by
  simp only [minorP, map_sub, map_mul, MvPolynomial.eval_X]

theorem eval_linP (z : Fin (n + 1) → ℂ) (i : Fin (p + 1)) (j : Fin (q + 1)) :
    MvPolynomial.eval z (linP e A B i j) = ∑ c, kron e A B (e (i, j)) c * z c := by
  rw [linP, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

theorem kron_row_tens (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) (i : Fin (p + 1))
    (j : Fin (q + 1)) :
    ∑ c, kron e A B (e (i, j)) c * tens e x y c = mv A x i * mv B y j := by
  have h1 := congrFun (mulV_kron_tens e A B x y) (e (i, j))
  rw [tens_apply] at h1
  exact h1

theorem projAlg_Yk : ProjAlg n (Yk e A B k) := by
  refine ⟨{f | (∃ (m m' : Fin (p + 1)) (l l' : Fin (q + 1)), f = minorP e m m' l l') ∨
    (∃ (i : Fin (p + 1)) (j : Fin (q + 1)), k < i.val + j.val ∧ f = linP e A B i j)}, ?_, ?_⟩
  · rintro f (⟨m, m', l, l', rfl⟩ | ⟨i, j, _, rfl⟩)
    · exact ⟨1 + 1, ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
        ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _))⟩
    · exact ⟨1, MvPolynomial.IsHomogeneous.sum _ _ _
        (fun a _ => MvPolynomial.isHomogeneous_C_mul_X _ _)⟩
  · intro P
    constructor
    · rintro ⟨x, y, hx, hy, hP, hk⟩
      refine ⟨tens e x y, tens_ne_zero e hx hy, hP, ?_⟩
      rintro f (⟨m, m', l, l', rfl⟩ | ⟨i, j, hij, rfl⟩)
      · rw [eval_minorP]
        simp only [tens_apply]
        ring
      · rw [eval_linP, kron_row_tens]
        exact hk i j hij
    · rintro ⟨z, hz, hP, hf⟩
      have hmin : ∀ (m m' : Fin (p + 1)) (l l' : Fin (q + 1)),
          z (e (m, l)) * z (e (m', l')) = z (e (m, l')) * z (e (m', l)) := by
        intro m m' l l'
        have h1 := hf (minorP e m m' l l') (Or.inl ⟨m, m', l, l', rfl⟩)
        rw [eval_minorP] at h1
        exact sub_eq_zero.mp h1
      obtain ⟨x, y, hx, hy, hxy⟩ := tens_of_minors e z hz hmin
      subst hxy
      refine ⟨x, y, hx, hy, hP, ?_⟩
      intro i j hij
      have h1 := hf (linP e A B i j) (Or.inr ⟨i, j, hij, rfl⟩)
      rw [eval_linP, kron_row_tens] at h1
      exact h1

theorem Lform_eval (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) (s : ℕ) :
    ∑ c, (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        if i.val + j.val = s then kron e A B (e (i, j)) c else 0) * tens e x y c =
      ∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        if i.val + j.val = s then mv A x i * mv B y j else 0 := by
  calc ∑ c, (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        if i.val + j.val = s then kron e A B (e (i, j)) c else 0) * tens e x y c
      = ∑ c, ∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
          (if i.val + j.val = s then kron e A B (e (i, j)) c * tens e x y c else 0) := by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [ite_mul, zero_mul]
    _ = ∑ i : Fin (p + 1), ∑ c, ∑ j : Fin (q + 1),
          (if i.val + j.val = s then kron e A B (e (i, j)) c * tens e x y c else 0) :=
        Finset.sum_comm
    _ = ∑ i : Fin (p + 1), ∑ j : Fin (q + 1), ∑ c,
          (if i.val + j.val = s then kron e A B (e (i, j)) c * tens e x y c else 0) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
          if i.val + j.val = s then mv A x i * mv B y j else 0 := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        by_cases hP : i.val + j.val = s
        · simp only [if_pos hP]
          exact kron_row_tens e A B x y i j
        · simp only [if_neg hP]
          exact Finset.sum_const_zero

/-- (M6): `Yk` is `SmallSupport n k`: the `k + 1` anti-diagonal forms have no common zero on it. -/
theorem smallSupport_Yk (A' : Fin (p + 1) → Fin (p + 1) → ℂ) (B' : Fin (q + 1) → Fin (q + 1) → ℂ)
    (hA1 : ∀ x, mv A' (mv A x) = x) (hB1 : ∀ y, mv B' (mv B y) = y) :
    SmallSupport n k (Yk e A B k) := by
  refine ⟨projAlg_Yk e A B k, fun s c => ∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
    if i.val + j.val = s.val then kron e A B (e (i, j)) c else 0, ?_⟩
  rintro z hz ⟨x, y, hx, hy, hP, hk⟩
  have hx' : mv A x ≠ 0 := mv_ne_zero hA1 hx
  have hy' : mv B y ≠ 0 := mv_ne_zero hB1 hy
  obtain ⟨i₁, hi₁, hi₁last⟩ := exists_last hx'
  obtain ⟨j₁, hj₁, hj₁last⟩ := exists_last hy'
  have hle : i₁.val + j₁.val ≤ k := by
    by_contra hcon
    exact mul_ne_zero hi₁ hj₁ (hk i₁ j₁ (Nat.lt_of_not_le hcon))
  refine ⟨⟨i₁.val + j₁.val, Nat.lt_succ_of_le hle⟩, ?_⟩
  intro h0
  have h1 : ∑ c, (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      if i.val + j.val = i₁.val + j₁.val then kron e A B (e (i, j)) c else 0) * tens e x y c = 0 :=
    dot_eq_zero_of_projPt_eq (tens_ne_zero e hx hy) hP.symm
      (fun c => ∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        if i.val + j.val = i₁.val + j₁.val then kron e A B (e (i, j)) c else 0) h0
  rw [Lform_eval, diag_sum_last i₁ j₁ hi₁last hj₁last] at h1
  exact mul_ne_zero hi₁ hj₁ h1

end SegreAlg

/-! ## Stage 4 (hodge-segre): assembly -/

section SegreMain
variable {p q n : ℕ} (e : Fin (p + 1) × Fin (q + 1) ≃ Fin (n + 1))

/-- (M7): if `(g, h)` is good for the chain, the chain lies in the domain of the homotopy. -/
theorem chainIn_Wset (k : ℕ) {c : Chain (2 * k) (HSpace n)} (hcX : ChainIn (Segre e) c)
    (θ : Par p q) (hθ : GoodFor e c θ)
    (A' : Fin (p + 1) → Fin (p + 1) → ℂ) (B' : Fin (q + 1) → Fin (q + 1) → ℂ)
    (hA1 : ∀ x, mv A' (mv (gOf θ) x) = x) (hB1 : ∀ y, mv B' (mv (hOf θ) y) = y) :
    ChainIn (Wset e (gOf θ) (hOf θ) k) c := by
  intro s hs t
  obtain ⟨x, y, hx, hy, hP⟩ := hcX s hs t
  refine ⟨⟨x, y, hx, hy, hP⟩, ?_⟩
  have hx' : mv (gOf θ) x ≠ 0 := mv_ne_zero hA1 hx
  have hy' : mv (hOf θ) y ≠ 0 := mv_ne_zero hB1 hy
  obtain ⟨i₀, hi₀, hi₀first⟩ := exists_first hx'
  obtain ⟨j₀, hj₀, hj₀first⟩ := exists_first hy'
  have hcar : projPt (tens e x y) ∈ OMA.HodgeChainAvoidance.carrier c :=
    ⟨⟨s, Finsupp.mem_support_iff.mpr hs⟩, t, hP.symm⟩
  have hle : i₀.val + j₀.val ≤ k := by
    by_contra hcon
    have hi0 := i₀.isLt
    have hj0 := j₀.isLt
    by_cases hik : i₀.val ≤ k + 1
    · have h1 : i₀.val + (k + 1 - i₀.val) = k + 1 := by omega
      have h2 : i₀.val ≤ p + 1 := by omega
      have h3 : k + 1 - i₀.val ≤ q + 1 := by omega
      refine hθ x y hx hy hcar i₀.val (k + 1 - i₀.val) h1 h2 h3 ⟨?_, ?_⟩
      · intro r hr
        exact hi₀first r hr
      · intro r hr
        exact hj₀first r (by omega)
    · have h1 : k + 1 + 0 = k + 1 := by omega
      have h2 : k + 1 ≤ p + 1 := by omega
      have h3 : 0 ≤ q + 1 := by omega
      refine hθ x y hx hy hcar (k + 1) 0 h1 h2 h3 ⟨?_, ?_⟩
      · intro r hr
        exact hi₀first r (by omega)
      · intro r hr
        exact absurd hr (Nat.not_lt_zero _)
  have hpos := St_pos_of_first e (gOf θ) (hOf θ) k x y hx hy hx' hy' i₀ j₀ hi₀ hj₀ hle
  rw [← hP]
  exact hpos.ne'

/-- **The conclusion of `main` for the Segre variety `P^p × P^q ⊆ P^n`, in every degree.**
No smoothness of `X`, no period hypothesis and no bound on `k` are used.
Not a proof of the Hodge conjecture: `P^p × P^q` is a classically known case. -/
theorem hodge_segre (k : ℕ) (c : Chain (2 * k) (HSpace n)) (hcX : ChainIn (Segre e) c)
    (hcS : IsSmoothChain c) (hcC : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ Segre e ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn (Segre e) b ∧ boundary (2 * k) b = c - a := by
  obtain ⟨θ, A', B', hgood, hA1, hA2, hB1, hB2⟩ := exists_good_invertible (p := p) (q := q) e hcS
  have hcW := chainIn_Wset e k hcX θ hgood A' B' hA1 hB1
  exact family_core @homotopy_boundary_all (Yk_subset e (gOf θ) (hOf θ) k)
    (smallSupport_Yk e (gOf θ) (hOf θ) k A' B' hA1 hB1)
    (Bfam e (gOf θ) (hOf θ) k A' B') (continuous_Bfam e (gOf θ) (hOf θ) k A' B')
    (segre_hlift e (gOf θ) (hOf θ) k A' B' hA1 hA2 hB1 hB2) c hcW hcC

/-- `main` of `statement.lean`, restricted to `X = Segre e`. The period hypothesis `hper` and the
hypotheses `hX`, `hk` are not used. Not a proof of the Hodge conjecture. -/
theorem main_segre (d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X) (hXS : X = Segre e)
    (k : ℕ) (hk : k ≤ d)
    (c : Chain (2 * k) (HSpace n)) (hcX : ChainIn X c) (hcS : IsSmoothChain c) (hcC : IsCycle c)
    (hper : ∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  subst hXS
  exact hodge_segre e k c hcX hcS hcC

end SegreMain

/-- The standard bijection of index sets, for `n = p * q + p + q`. -/
def segreEquiv (p q : ℕ) : Fin (p + 1) × Fin (q + 1) ≃ Fin (p * q + p + q + 1) :=
  finProdFinEquiv.trans (finCongr (by ring))

/-- `hodge_segre` for the standard Segre embedding `P^p × P^q ⊆ P^(pq+p+q)`: the hypothesis
"`e` is a bijection" of `hodge_segre` is satisfiable for all `p`, `q`. -/
theorem hodge_segre_std (p q k : ℕ) (c : Chain (2 * k) (HSpace (p * q + p + q)))
    (hcX : ChainIn (Segre (segreEquiv p q)) c) (hcS : IsSmoothChain c) (hcC : IsCycle c) :
    ∃ Y : Set (HSpace (p * q + p + q)), Y ⊆ Segre (segreEquiv p q) ∧
      SmallSupport (p * q + p + q) k Y ∧
      ∃ a : Chain (2 * k) (HSpace (p * q + p + q)), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace (p * q + p + q)),
          ChainIn (Segre (segreEquiv p q)) b ∧ boundary (2 * k) b = c - a :=
  hodge_segre (segreEquiv p q) k c hcX hcS hcC

/-! ## Stage 5 (hodge-segre): the Segre variety satisfies `SmoothProj n (p + q)` -/

section SegreSmooth
variable {p q n : ℕ} (e : Fin (p + 1) × Fin (q + 1) ≃ Fin (n + 1))

/-- The Segre variety is cut out by the 2×2 minors. -/
theorem projAlg_segre : ProjAlg n (Segre e) := by
  refine ⟨{f | ∃ (m m' : Fin (p + 1)) (l l' : Fin (q + 1)), f = minorP e m m' l l'}, ?_, ?_⟩
  · rintro f ⟨m, m', l, l', rfl⟩
    exact ⟨1 + 1, ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
      ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _))⟩
  · intro P
    constructor
    · rintro ⟨x, y, hx, hy, hP⟩
      refine ⟨tens e x y, tens_ne_zero e hx hy, hP, ?_⟩
      rintro f ⟨m, m', l, l', rfl⟩
      rw [eval_minorP]
      simp only [tens_apply]
      ring
    · rintro ⟨z, hz, hP, hf⟩
      have hmin : ∀ (m m' : Fin (p + 1)) (l l' : Fin (q + 1)),
          z (e (m, l)) * z (e (m', l')) = z (e (m, l')) * z (e (m', l)) := by
        intro m m' l l'
        have h1 := hf (minorP e m m' l l') ⟨m, m', l, l', rfl⟩
        rw [eval_minorP] at h1
        exact sub_eq_zero.mp h1
      obtain ⟨x, y, hx, hy, hxy⟩ := tens_of_minors e z hz hmin
      subst hxy
      exact ⟨x, y, hx, hy, hP⟩

theorem continuous_tens :
    Continuous (fun xy : (Fin (p + 1) → ℂ) × (Fin (q + 1) → ℂ) => tens e xy.1 xy.2) := by
  refine continuous_pi (fun c => ?_)
  show Continuous (fun xy : (Fin (p + 1) → ℂ) × (Fin (q + 1) → ℂ) =>
    xy.1 (e.symm c).1 * xy.2 (e.symm c).2)
  exact ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)

theorem isConnected_segre : IsConnected (Segre e) := by
  have h1 : IsConnected ({0}ᶜ : Set (Fin (p + 1) → ℂ)) :=
    isConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (one_lt_finrank_vec p)) (0 : Fin (p + 1) → ℂ)
  have h2 : IsConnected ({0}ᶜ : Set (Fin (q + 1) → ℂ)) :=
    isConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (one_lt_finrank_vec q)) (0 : Fin (q + 1) → ℂ)
  have hcont : ContinuousOn
      (fun xy : (Fin (p + 1) → ℂ) × (Fin (q + 1) → ℂ) => projPt (tens e xy.1 xy.2))
      (({0}ᶜ : Set (Fin (p + 1) → ℂ)) ×ˢ ({0}ᶜ : Set (Fin (q + 1) → ℂ))) :=
    (continuousOn_projPt n).comp (continuous_tens e).continuousOn
      (fun xy hxy => tens_ne_zero e hxy.1 hxy.2)
  have h := (h1.prod h2).image
    (fun xy : (Fin (p + 1) → ℂ) × (Fin (q + 1) → ℂ) => projPt (tens e xy.1 xy.2)) hcont
  have heq : Segre e =
      (fun xy : (Fin (p + 1) → ℂ) × (Fin (q + 1) → ℂ) => projPt (tens e xy.1 xy.2)) ''
        (({0}ᶜ : Set (Fin (p + 1) → ℂ)) ×ˢ ({0}ᶜ : Set (Fin (q + 1) → ℂ))) := by
    ext P
    constructor
    · rintro ⟨x, y, hx, hy, hP⟩
      exact ⟨(x, y), ⟨hx, hy⟩, hP⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hP⟩
      exact ⟨x, y, hx, hy, hP⟩
  rw [heq]
  exact h

/-- Glue two chart parameter vectors. -/
def joinU (f : Fin p → ℂ) (g : Fin q → ℂ) : Fin (p + q) → ℂ :=
  fun i => Fin.addCases (motive := fun _ => ℂ) f g i

theorem joinU_left (f : Fin p → ℂ) (g : Fin q → ℂ) (a : Fin p) :
    joinU f g (Fin.castAdd q a) = f a := by
  show Fin.addCases (motive := fun _ => ℂ) f g (Fin.castAdd q a) = f a
  first
    | exact Fin.addCases_left a
    | simp

theorem joinU_right (f : Fin p → ℂ) (g : Fin q → ℂ) (b : Fin q) :
    joinU f g (Fin.natAdd p b) = g b := by
  show Fin.addCases (motive := fun _ => ℂ) f g (Fin.natAdd p b) = g b
  first
    | exact Fin.addCases_right b
    | simp

def chL (u : Fin (p + q) → ℂ) : Fin p → ℂ := fun a => u (Fin.castAdd q a)
def chR (u : Fin (p + q) → ℂ) : Fin q → ℂ := fun b => u (Fin.natAdd p b)

theorem chL_joinU (f : Fin p → ℂ) (g : Fin q → ℂ) : chL (joinU f g) = f :=
  funext (fun a => joinU_left f g a)

theorem chR_joinU (f : Fin p → ℂ) (g : Fin q → ℂ) : chR (joinU f g) = g :=
  funext (fun b => joinU_right f g b)

theorem chL_diffC : Differentiable ℂ (fun u : Fin (p + q) → ℂ => chL u) :=
  differentiable_pi.mpr (fun a => differentiable_apply (Fin.castAdd q a))

theorem chR_diffC : Differentiable ℂ (fun u : Fin (p + q) → ℂ => chR u) :=
  differentiable_pi.mpr (fun b => differentiable_apply (Fin.natAdd p b))

theorem chL_diffR : Differentiable ℝ (fun u : Fin (p + q) → ℂ => chL u) :=
  differentiable_pi.mpr (fun a => differentiable_apply (Fin.castAdd q a))

theorem chR_diffR : Differentiable ℝ (fun u : Fin (p + q) → ℂ => chR u) :=
  differentiable_pi.mpr (fun b => differentiable_apply (Fin.natAdd p b))

theorem gch_div {r : ℕ} (i : Fin (r + 1)) (w : Fin (r + 1) → ℂ) (hwi : w i ≠ 0) :
    gch i (fun a => w (i.succAbove a) / w i) = (w i)⁻¹ • w := by
  funext l
  rcases Fin.eq_self_or_eq_succAbove i l with h | ⟨a, h⟩
  · rw [h, gch_same, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hwi]
  · rw [h, gch_succ, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

theorem tens_smul (α β : ℂ) (x : Fin (p + 1) → ℂ) (y : Fin (q + 1) → ℂ) :
    tens e (α • x) (β • y) = (α * β) • tens e x y := by
  funext c
  show α * x (e.symm c).1 * (β * y (e.symm c).2) = α * β * (x (e.symm c).1 * y (e.symm c).2)
  ring

/-- The chart: a product of two affine charts, followed by the Segre map. -/
def gS (m₀ : Fin (p + 1)) (l₀ : Fin (q + 1)) (u : Fin (p + q) → ℂ) : Fin (n + 1) → ℂ :=
  tens e (gch m₀ (chL u)) (gch l₀ (chR u))

/-- The inverse chart: ratios of entries of one column of the projector. -/
noncomputable def hS (m₀ : Fin (p + 1)) (l₀ : Fin (q + 1)) (P : HSpace n) : Fin (p + q) → ℂ :=
  joinU (fun a : Fin p => P (e (m₀.succAbove a, l₀), e (m₀, l₀)) / P (e (m₀, l₀), e (m₀, l₀)))
    (fun b : Fin q => P (e (m₀, l₀.succAbove b), e (m₀, l₀)) / P (e (m₀, l₀), e (m₀, l₀)))

variable (m₀ : Fin (p + 1)) (l₀ : Fin (q + 1))

theorem gS_ne (u : Fin (p + q) → ℂ) : gS e m₀ l₀ u ≠ 0 :=
  tens_ne_zero e (gch_ne _ _) (gch_ne _ _)

theorem gS_c0 (u : Fin (p + q) → ℂ) : gS e m₀ l₀ u (e (m₀, l₀)) = 1 := by
  show tens e (gch m₀ (chL u)) (gch l₀ (chR u)) (e (m₀, l₀)) = 1
  rw [tens_apply, gch_same, gch_same, one_mul]

theorem gS_left (u : Fin (p + q) → ℂ) (a : Fin p) :
    gS e m₀ l₀ u (e (m₀.succAbove a, l₀)) = chL u a := by
  show tens e (gch m₀ (chL u)) (gch l₀ (chR u)) (e (m₀.succAbove a, l₀)) = chL u a
  rw [tens_apply, gch_succ, gch_same, mul_one]

theorem gS_right (u : Fin (p + q) → ℂ) (b : Fin q) :
    gS e m₀ l₀ u (e (m₀, l₀.succAbove b)) = chR u b := by
  show tens e (gch m₀ (chL u)) (gch l₀ (chR u)) (e (m₀, l₀.succAbove b)) = chR u b
  rw [tens_apply, gch_same, gch_succ, one_mul]

theorem projPt_gS_diag_ne (u : Fin (p + q) → ℂ) :
    projPt (gS e m₀ l₀ u) (e (m₀, l₀), e (m₀, l₀)) ≠ 0 := by
  have h1 : gS e m₀ l₀ u (e (m₀, l₀)) ≠ 0 := by
    rw [gS_c0]
    exact one_ne_zero
  show gS e m₀ l₀ u (e (m₀, l₀)) * star (gS e m₀ l₀ u (e (m₀, l₀))) /
    (∑ j, gS e m₀ l₀ u j * star (gS e m₀ l₀ u j)) ≠ 0
  exact div_ne_zero (mul_ne_zero h1 (star_ne_zero.mpr h1)) (normSum_ne_zero' (gS_ne e m₀ l₀ u))

theorem hS_left (P : HSpace n) (a : Fin p) :
    hS e m₀ l₀ P (Fin.castAdd q a) =
      P (e (m₀.succAbove a, l₀), e (m₀, l₀)) / P (e (m₀, l₀), e (m₀, l₀)) :=
  joinU_left _ _ a

theorem hS_right (P : HSpace n) (b : Fin q) :
    hS e m₀ l₀ P (Fin.natAdd p b) =
      P (e (m₀, l₀.succAbove b), e (m₀, l₀)) / P (e (m₀, l₀), e (m₀, l₀)) :=
  joinU_right _ _ b

theorem hS_gS (u : Fin (p + q) → ℂ) : hS e m₀ l₀ (projPt (gS e m₀ l₀ u)) = u := by
  have hD := normSum_ne_zero' (gS_ne e m₀ l₀ u)
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · have key : hS e m₀ l₀ (projPt (gS e m₀ l₀ u)) (Fin.castAdd q a) = chL u a := by
      rw [hS_left]
      show gS e m₀ l₀ u (e (m₀.succAbove a, l₀)) * star (gS e m₀ l₀ u (e (m₀, l₀))) /
          (∑ j, gS e m₀ l₀ u j * star (gS e m₀ l₀ u j)) /
        (gS e m₀ l₀ u (e (m₀, l₀)) * star (gS e m₀ l₀ u (e (m₀, l₀))) /
          (∑ j, gS e m₀ l₀ u j * star (gS e m₀ l₀ u j))) = chL u a
      rw [div_div_div_cancel_right₀ hD, gS_c0, gS_left, star_one, mul_one, mul_one, div_one]
    exact key
  · have key : hS e m₀ l₀ (projPt (gS e m₀ l₀ u)) (Fin.natAdd p b) = chR u b := by
      rw [hS_right]
      show gS e m₀ l₀ u (e (m₀, l₀.succAbove b)) * star (gS e m₀ l₀ u (e (m₀, l₀))) /
          (∑ j, gS e m₀ l₀ u j * star (gS e m₀ l₀ u j)) /
        (gS e m₀ l₀ u (e (m₀, l₀)) * star (gS e m₀ l₀ u (e (m₀, l₀))) /
          (∑ j, gS e m₀ l₀ u j * star (gS e m₀ l₀ u j))) = chR u b
      rw [div_div_div_cancel_right₀ hD, gS_c0, gS_right, star_one, mul_one, mul_one, div_one]
    exact key

theorem gS_coord_diffC (c : Fin (n + 1)) :
    Differentiable ℂ (fun u : Fin (p + q) → ℂ => gS e m₀ l₀ u c) := by
  show Differentiable ℂ (fun u : Fin (p + q) → ℂ =>
    gch m₀ (chL u) (e.symm c).1 * gch l₀ (chR u) (e.symm c).2)
  exact ((gch_coord_diffC m₀ (e.symm c).1).comp chL_diffC).mul
    ((gch_coord_diffC l₀ (e.symm c).2).comp chR_diffC)

theorem gS_coord_diffR (c : Fin (n + 1)) :
    Differentiable ℝ (fun u : Fin (p + q) → ℂ => gS e m₀ l₀ u c) := by
  show Differentiable ℝ (fun u : Fin (p + q) → ℂ =>
    gch m₀ (chL u) (e.symm c).1 * gch l₀ (chR u) (e.symm c).2)
  exact ((gch_coord_diffR m₀ (e.symm c).1).comp chL_diffR).mul
    ((gch_coord_diffR l₀ (e.symm c).2).comp chR_diffR)

theorem gS_diffC : Differentiable ℂ (gS e m₀ l₀) :=
  differentiable_pi.mpr (fun c => gS_coord_diffC e m₀ l₀ c)

theorem differentiableAt_fS (u : Fin (p + q) → ℂ) :
    DifferentiableAt ℝ (fun t : Fin (p + q) → ℂ => projPt (gS e m₀ l₀ t)) u := by
  apply differentiableAt_pi.mpr
  intro ij
  show DifferentiableAt ℝ (fun t : Fin (p + q) → ℂ =>
    gS e m₀ l₀ t ij.1 * star (gS e m₀ l₀ t ij.2) / ∑ l, gS e m₀ l₀ t l * star (gS e m₀ l₀ t l)) u
  simp only [div_eq_mul_inv]
  have hg : ∀ l, DifferentiableAt ℝ (fun t : Fin (p + q) → ℂ => gS e m₀ l₀ t l) u :=
    fun l => (gS_coord_diffR e m₀ l₀ l).differentiableAt
  have hden : DifferentiableAt ℝ
      (fun t : Fin (p + q) → ℂ => ∑ l, gS e m₀ l₀ t l * star (gS e m₀ l₀ t l)) u :=
    DifferentiableAt.fun_sum (fun l _ => (hg l).mul (hg l).star)
  exact ((hg ij.1).mul (hg ij.2).star).mul (hden.inv (normSum_ne_zero' (gS_ne e m₀ l₀ u)))

theorem differentiableAt_hS {P : HSpace n} (hP : P (e (m₀, l₀), e (m₀, l₀)) ≠ 0) :
    DifferentiableAt ℝ (hS e m₀ l₀) P := by
  apply differentiableAt_pi.mpr
  intro i
  have h2 : DifferentiableAt ℝ (fun P' : HSpace n => P' (e (m₀, l₀), e (m₀, l₀))) P :=
    differentiableAt_apply (e (m₀, l₀), e (m₀, l₀)) P
  have hden : DifferentiableAt ℝ (fun P' : HSpace n => (P' (e (m₀, l₀), e (m₀, l₀)))⁻¹) P :=
    h2.inv hP
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · have hf : (fun P' : HSpace n => hS e m₀ l₀ P' (Fin.castAdd q a)) = fun P' =>
        P' (e (m₀.succAbove a, l₀), e (m₀, l₀)) * (P' (e (m₀, l₀), e (m₀, l₀)))⁻¹ :=
      funext (fun P' => by rw [hS_left, div_eq_mul_inv])
    have h1 : DifferentiableAt ℝ
        (fun P' : HSpace n => P' (e (m₀.succAbove a, l₀), e (m₀, l₀))) P :=
      differentiableAt_apply (e (m₀.succAbove a, l₀), e (m₀, l₀)) P
    have key : DifferentiableAt ℝ (fun P' : HSpace n =>
        P' (e (m₀.succAbove a, l₀), e (m₀, l₀)) * (P' (e (m₀, l₀), e (m₀, l₀)))⁻¹) P :=
      h1.mul hden
    exact (congrArg (fun F : HSpace n → ℂ => DifferentiableAt ℝ F P) hf).mpr key
  · have hf : (fun P' : HSpace n => hS e m₀ l₀ P' (Fin.natAdd p b)) = fun P' =>
        P' (e (m₀, l₀.succAbove b), e (m₀, l₀)) * (P' (e (m₀, l₀), e (m₀, l₀)))⁻¹ :=
      funext (fun P' => by rw [hS_right, div_eq_mul_inv])
    have h1 : DifferentiableAt ℝ
        (fun P' : HSpace n => P' (e (m₀, l₀.succAbove b), e (m₀, l₀))) P :=
      differentiableAt_apply (e (m₀, l₀.succAbove b), e (m₀, l₀)) P
    have key : DifferentiableAt ℝ (fun P' : HSpace n =>
        P' (e (m₀, l₀.succAbove b), e (m₀, l₀)) * (P' (e (m₀, l₀), e (m₀, l₀)))⁻¹) P :=
      h1.mul hden
    exact (congrArg (fun F : HSpace n → ℂ => DifferentiableAt ℝ F P) hf).mpr key

theorem continuousOn_hS :
    ContinuousOn (hS e m₀ l₀)
      (Segre e ∩ {P : HSpace n | P (e (m₀, l₀), e (m₀, l₀)) ≠ 0}) :=
  fun P hP => (differentiableAt_hS e m₀ l₀ hP.2).continuousAt.continuousWithinAt

theorem fS_fderiv_injective (u : Fin (p + q) → ℂ) :
    Function.Injective (fderiv ℝ (fun t : Fin (p + q) → ℂ => projPt (gS e m₀ l₀ t)) u) := by
  have hf := differentiableAt_fS e m₀ l₀ u
  have hh : DifferentiableAt ℝ (hS e m₀ l₀)
      ((fun t : Fin (p + q) → ℂ => projPt (gS e m₀ l₀ t)) u) :=
    differentiableAt_hS e m₀ l₀ (projPt_gS_diag_ne e m₀ l₀ u)
  have hid : hS e m₀ l₀ ∘ (fun t : Fin (p + q) → ℂ => projPt (gS e m₀ l₀ t)) = id :=
    funext (fun t => hS_gS e m₀ l₀ t)
  have hcomp := fderiv_comp u hh hf
  rw [hid, fderiv_id] at hcomp
  intro v w hvw
  have h1 := congrArg (fun T : (Fin (p + q) → ℂ) →L[ℝ] (Fin (p + q) → ℂ) => T v) hcomp
  have h2 := congrArg (fun T : (Fin (p + q) → ℂ) →L[ℝ] (Fin (p + q) → ℂ) => T w) hcomp
  calc v = (fderiv ℝ (hS e m₀ l₀) ((fun t : Fin (p + q) → ℂ => projPt (gS e m₀ l₀ t)) u))
            ((fderiv ℝ (fun t : Fin (p + q) → ℂ => projPt (gS e m₀ l₀ t)) u) v) := h1
    _ = (fderiv ℝ (hS e m₀ l₀) ((fun t : Fin (p + q) → ℂ => projPt (gS e m₀ l₀ t)) u))
            ((fderiv ℝ (fun t : Fin (p + q) → ℂ => projPt (gS e m₀ l₀ t)) u) w) := by rw [hvw]
    _ = w := h2.symm

/-- **The Segre variety `P^p × P^q ⊆ P^n` is a smooth projective variety of dimension `p + q`,
in the sense of `statement.lean`.** -/
theorem smoothProj_segre : SmoothProj n (p + q) (Segre e) := by
  refine ⟨projAlg_segre e, isConnected_segre e, ?_⟩
  rintro P ⟨x, y, hx, hy, rfl⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m, x m ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨l₀, hl₀⟩ : ∃ l, y l ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  refine ⟨Set.univ, {P : HSpace n | P (e (m₀, l₀), e (m₀, l₀)) ≠ 0}, gS e m₀ l₀, hS e m₀ l₀,
    ⟨isOpen_univ, (gS_diffC e m₀ l₀).differentiableOn,
      fun u _ => ⟨gS_ne e m₀ l₀ u, gch m₀ (chL u), gch l₀ (chR u), gch_ne _ _, gch_ne _ _, rfl⟩⟩,
    isOpen_ne_fun (continuous_apply (e (m₀, l₀), e (m₀, l₀))) continuous_const, ?_, ?_,
    continuousOn_hS e m₀ l₀, fun u _ => hS_gS e m₀ l₀ u,
    fun u _ => fS_fderiv_injective e m₀ l₀ u⟩
  · have hc0 : tens e x y (e (m₀, l₀)) ≠ 0 := by
      rw [tens_apply]
      exact mul_ne_zero hm₀ hl₀
    show tens e x y (e (m₀, l₀)) * star (tens e x y (e (m₀, l₀))) /
      (∑ j, tens e x y j * star (tens e x y j)) ≠ 0
    exact div_ne_zero (mul_ne_zero hc0 (star_ne_zero.mpr hc0))
      (normSum_ne_zero' (tens_ne_zero e hx hy))
  · ext P
    constructor
    · rintro ⟨u, _, rfl⟩
      exact ⟨⟨gch m₀ (chL u), gch l₀ (chR u), gch_ne _ _, gch_ne _ _, rfl⟩,
        projPt_gS_diag_ne e m₀ l₀ u⟩
    · rintro ⟨⟨x', y', hx', hy', rfl⟩, hV⟩
      have hV' : projPt (tens e x' y') (e (m₀, l₀), e (m₀, l₀)) ≠ 0 := hV
      have hc : tens e x' y' (e (m₀, l₀)) ≠ 0 := by
        intro h0
        apply hV'
        show tens e x' y' (e (m₀, l₀)) * star (tens e x' y' (e (m₀, l₀))) /
          (∑ j, tens e x' y' j * star (tens e x' y' j)) = 0
        rw [h0, zero_mul, zero_div]
      rw [tens_apply] at hc
      have hxm : x' m₀ ≠ 0 := left_ne_zero_of_mul hc
      have hyl : y' l₀ ≠ 0 := right_ne_zero_of_mul hc
      refine ⟨joinU (fun a => x' (m₀.succAbove a) / x' m₀) (fun b => y' (l₀.succAbove b) / y' l₀),
        Set.mem_univ _, ?_⟩
      show projPt (tens e
          (gch m₀ (chL (joinU (fun a => x' (m₀.succAbove a) / x' m₀)
            (fun b => y' (l₀.succAbove b) / y' l₀))))
          (gch l₀ (chR (joinU (fun a => x' (m₀.succAbove a) / x' m₀)
            (fun b => y' (l₀.succAbove b) / y' l₀))))) = projPt (tens e x' y')
      rw [chL_joinU, chR_joinU, gch_div m₀ x' hxm, gch_div l₀ y' hyl, tens_smul]
      exact projPt_smul' _ (mul_ne_zero (inv_ne_zero hxm) (inv_ne_zero hyl))

end SegreSmooth

/-- **`main` of `statement.lean` holds for the Segre variety `X = P^p × P^q ⊆ P^n` with
`d = p + q`**: it is a smooth projective variety of dimension `p + q` in the sense of the
statement, and for it the body of `main` holds in every degree `k ≤ p + q`.
Not a proof of the Hodge conjecture: `P^p × P^q` is a classically known case, and the period
hypothesis is not used. -/
theorem main_holds_for_segre {p q n : ℕ} (e : Fin (p + 1) × Fin (q + 1) ≃ Fin (n + 1)) :
    SmoothProj n (p + q) (Segre e) ∧
    ∀ k : ℕ, k ≤ p + q →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn (Segre e) c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest (Segre e) (p + q) k ω →
      period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ Segre e ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn (Segre e) b ∧ boundary (2 * k) b = c - a :=
  ⟨smoothProj_segre e, fun k _ c hcX hcS hcC _ => hodge_segre e k c hcX hcS hcC⟩

/-- The same for the standard Segre embedding `P^p × P^q ⊆ P^(pq+p+q)`. -/
theorem main_holds_for_segre_std (p q : ℕ) :
    SmoothProj (p * q + p + q) (p + q) (Segre (segreEquiv p q)) ∧
    ∀ k : ℕ, k ≤ p + q →
    ∀ c : Chain (2 * k) (HSpace (p * q + p + q)), ChainIn (Segre (segreEquiv p q)) c →
      IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace (p * q + p + q)) (2 * k),
      OffDiagonalTest (Segre (segreEquiv p q)) (p + q) k ω → period ω c = 0) →
    ∃ Y : Set (HSpace (p * q + p + q)), Y ⊆ Segre (segreEquiv p q) ∧
      SmallSupport (p * q + p + q) k Y ∧
      ∃ a : Chain (2 * k) (HSpace (p * q + p + q)), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace (p * q + p + q)),
          ChainIn (Segre (segreEquiv p q)) b ∧ boundary (2 * k) b = c - a :=
  main_holds_for_segre (segreEquiv p q)

end OMA.S_wp_hodge_conjecture

#print axioms OMA.S_wp_hodge_conjecture.main_holds_for_segre
#print axioms OMA.S_wp_hodge_conjecture.main_holds_for_segre_std
#print axioms OMA.S_wp_hodge_conjecture.hodge_segre
#print axioms OMA.S_wp_hodge_conjecture.smoothProj_segre
