import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Tactic.Ring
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


/-! ## hodge-lean2: functoriality of the home-made chains (P1, P2, P3).
P1 and P3 start from hodge-lean's scratch-push.lean (boundary_pushChain's `add` case fixed).
P2 re-proves @CoreTaxxe's observation (lefttosolve desk note 462795) that `simplexPeriod` does not
depend on the chosen smooth extension, then pushes periods along continuous linear maps. -/

section Push
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

theorem boundary_single_P {k : ℕ} (s : Simplex (k + 1) E) (q : ℚ) :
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
  | zero => simp
  | add g h hg hh => simp only [map_add, hg, hh]
  | single s q =>
    rw [pushChain_single, boundary_single_P, boundary_single_P, map_smul, map_sum]
    simp only [pushChain_single, simplexFace_comp]

theorem mem_support_pushChain {k : ℕ} (f : C(E, F)) {b : Chain k E} {s' : Simplex k F}
    (hs' : pushChain f b s' ≠ 0) : ∃ s, b s ≠ 0 ∧ f.comp s = s' := by
  classical
  rw [pushChain, Finsupp.lmapDomain_apply] at hs'
  have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs')
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hmem
  exact ⟨s, Finsupp.mem_support_iff.mp hs, he⟩

theorem chainIn_pushChain {k : ℕ} (f : C(E, F)) {X : Set E} {Z : Set F}
    (hf : ∀ x ∈ X, f x ∈ Z) {b : Chain k E} (hb : ChainIn X b) : ChainIn Z (pushChain f b) := by
  intro s' hs' t
  obtain ⟨s, hs, rfl⟩ := mem_support_pushChain f hs'
  exact hf _ (hb s hs t)

theorem isCycle_pushChain {k : ℕ} (f : C(E, F)) {b : Chain k E} (hb : IsCycle b) :
    IsCycle (pushChain f b) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (pushChain f b) = 0
    change boundary j b = 0 at hb
    rw [boundary_pushChain, hb, map_zero]

end Push

section Periods

theorem stdSimplex_eq_inter' (j : ℕ) :
    stdSimplex j = (⋂ i, {u : Param j | 0 ≤ u i}) ∩ {u : Param j | ∑ i, u i ≤ 1} := by
  ext u
  simp [stdSimplex]

theorem isClosed_stdSimplex' (j : ℕ) : IsClosed (stdSimplex j) := by
  rw [stdSimplex_eq_inter']
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

theorem convex_stdSimplex' (j : ℕ) : Convex ℝ (stdSimplex j) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hx.2 ha
    have h2 := mul_le_mul_of_nonneg_left hy.2 hb
    linarith

/-- Every point of the affine simplex comes from a barycentric point (prepend 1 - Σ u). -/
theorem exists_bary {j : ℕ} {u : Param j} (hu : u ∈ stdSimplex j) :
    ∃ t : BarySimplex j, (fun i => t.val i.succ) = u := by
  refine ⟨⟨Fin.cons (1 - ∑ i, u i) u, ?_, ?_⟩, ?_⟩
  · intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [Fin.cons_zero]
      linarith [hu.2]
    · rw [Fin.cons_succ]
      exact hu.1 i
  · rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    ring
  · funext i
    show (Fin.cons (1 - ∑ i, u i) u : Fin (j + 1) → ℝ) i.succ = u i
    simp only [Fin.cons_succ]

/-- `simplexPeriod` can be computed with ANY smooth extension of the simplex
(re-proof of @CoreTaxxe's desk note 462795): two extensions agree on the closed simplex, hence with
their derivatives on its interior, and the frontier of a convex set is Lebesgue-null. -/
theorem simplexPeriod_eq {n j : ℕ} (ω : AmbientForm (HSpace n) j) (s : Simplex j (HSpace n))
    (g : Param j → HSpace n) (hg : ∀ r : ℕ, ContDiff ℝ r g)
    (hgs : ∀ t : BarySimplex j, g (fun i => t.val i.succ) = s t) :
    simplexPeriod ω s =
      ∫ t in stdSimplex j, ω (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ))) := by
  have hs : IsSmoothSimplex s := ⟨g, hg, hgs⟩
  have hext : simplexExtension s = Classical.choose hs := by
    unfold simplexExtension
    exact dif_pos hs
  have hspec := Classical.choose_spec hs
  have hagree : ∀ u ∈ stdSimplex j, simplexExtension s u = g u := by
    intro u hu
    obtain ⟨t, rfl⟩ := exists_bary hu
    rw [hext, hspec.2 t, hgs t]
  have hint : ∀ u ∈ interior (stdSimplex j),
      ω (simplexExtension s u) (fun i => fderiv ℝ (simplexExtension s) u (Pi.single i (1 : ℝ))) =
        ω (g u) (fun i => fderiv ℝ g u (Pi.single i (1 : ℝ))) := by
    intro u hu
    have hev : simplexExtension s =ᶠ[nhds u] g :=
      Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hu)
        (fun x hx => hagree x (interior_subset hx))
    rw [hagree u (interior_subset hu), hev.fderiv_eq]
  have hfr : volume (frontier (stdSimplex j)) = 0 :=
    (convex_stdSimplex' j).addHaar_frontier volume
  show ∫ t in stdSimplex j, ω (simplexExtension s t)
      (fun i => fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ))) = _
  refine setIntegral_congr_ae (isClosed_stdSimplex' j).measurableSet ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hfr] with x hx hxS
  have hxi : x ∈ interior (stdSimplex j) := by
    rw [← self_sdiff_frontier]
    exact ⟨hxS, hx⟩
  exact hint x hxi

theorem isSmoothSimplex_comp {n m j : ℕ} (T : HSpace n →L[ℝ] HSpace m) {s : Simplex j (HSpace n)}
    (hs : IsSmoothSimplex s) :
    IsSmoothSimplex ((⟨T, T.continuous⟩ : C(HSpace n, HSpace m)).comp s) := by
  obtain ⟨g, hg, hgs⟩ := hs
  exact ⟨fun t => T (g t), fun r => T.contDiff.comp (hg r), fun t => congrArg T (hgs t)⟩

/-- P2a: push-forward along a continuous linear map keeps chains smooth. -/
theorem isSmoothChain_pushChain {n m j : ℕ} (T : HSpace n →L[ℝ] HSpace m)
    {c : Chain j (HSpace n)} (hc : IsSmoothChain c) :
    IsSmoothChain (pushChain ⟨T, T.continuous⟩ c) := by
  intro s' hs'
  obtain ⟨s, hs, rfl⟩ := mem_support_pushChain _ hs'
  exact isSmoothSimplex_comp T (hc s hs)

theorem simplexPeriod_comp {n m j : ℕ} (T : HSpace n →L[ℝ] HSpace m)
    (ω : AmbientForm (HSpace m) j) {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s) :
    simplexPeriod ω ((⟨T, T.continuous⟩ : C(HSpace n, HSpace m)).comp s) =
      simplexPeriod (fun x => (ω (T x)).compContinuousLinearMap T) s := by
  obtain ⟨g, hg, hgs⟩ := hs
  have h1 := simplexPeriod_eq ω ((⟨T, T.continuous⟩ : C(HSpace n, HSpace m)).comp s)
    (fun t => T (g t)) (fun r => T.contDiff.comp (hg r)) (fun t => congrArg T (hgs t))
  rw [h1, simplexPeriod_eq _ s g hg hgs]
  refine setIntegral_congr_fun (isClosed_stdSimplex' j).measurableSet (fun t _ => ?_)
  have hd : DifferentiableAt ℝ g t := (hg 1).differentiable (by simp) t
  have hfd : fderiv ℝ (fun t => T (g t)) t = T.comp (fderiv ℝ g t) :=
    (T.hasFDerivAt.comp t hd.hasFDerivAt).fderiv
  try dsimp only
  rw [hfd]
  try rfl

/-- P2b: periods of a pushed-forward smooth chain are periods of the pulled-back form. -/
theorem period_pushChain {n m j : ℕ} (T : HSpace n →L[ℝ] HSpace m)
    (ω : AmbientForm (HSpace m) j) {c : Chain j (HSpace n)} (hc : IsSmoothChain c) :
    period ω (pushChain ⟨T, T.continuous⟩ c) =
      period (fun x => (ω (T x)).compContinuousLinearMap T) c := by
  unfold period
  rw [pushChain, Finsupp.lmapDomain_apply, Finsupp.sum_mapDomain_index]
  · refine Finsupp.sum_congr (fun s hs => ?_)
    try dsimp only
    rw [simplexPeriod_comp T ω (hc s (Finsupp.mem_support_iff.mp hs))]
  · intro b
    simp
  · intro b m₁ m₂
    push_cast
    ring

end Periods

section Kron

/-- P3 (hodge-lean's draft): Segre embedding in the projector model, entrywise. -/
theorem projPt_kron_entry {n m : ℕ} (z : Fin (n + 1) → ℂ) (w : Fin (m + 1) → ℂ)
    (i i' : Fin (n + 1)) (j j' : Fin (m + 1)) :
    (z i * w j) * star (z i' * w j') /
        (∑ p : Fin (n + 1) × Fin (m + 1), (z p.1 * w p.2) * star (z p.1 * w p.2)) =
      projPt z (i, i') * projPt w (j, j') := by
  have hden : (∑ p : Fin (n + 1) × Fin (m + 1), (z p.1 * w p.2) * star (z p.1 * w p.2)) =
      (∑ a, z a * star (z a)) * (∑ b, w b * star (w b)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [star_mul']
    ring
  rw [hden]
  simp only [projPt]
  rw [div_mul_div_comm, star_mul']
  congr 1
  ring

end Kron

end OMA.S_wp_hodge_conjecture
