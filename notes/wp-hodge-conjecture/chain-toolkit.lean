import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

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

/-! ## API for the home-made definitions (hodge-lean, batch 1) -/

section ChainAPI
variable {E : Type*} [TopologicalSpace E]

theorem chainIn_zero {k : ℕ} (X : Set E) : ChainIn X (0 : Chain k E) := by
  intro s hs
  exact absurd rfl hs

theorem chainIn_mono {k : ℕ} {X Y : Set E} (h : X ⊆ Y) {c : Chain k E} (hc : ChainIn X c) :
    ChainIn Y c := fun s hs t => h (hc s hs t)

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

theorem chainIn_neg {k : ℕ} {X : Set E} {c : Chain k E} (hc : ChainIn X c) :
    ChainIn X (-c) := by
  intro s hs t
  refine hc s ?_ t
  intro h
  apply hs
  rw [Finsupp.neg_apply, h, neg_zero]

theorem chainIn_sub {k : ℕ} {X : Set E} {c d : Chain k E} (hc : ChainIn X c)
    (hd : ChainIn X d) : ChainIn X (c - d) := by
  rw [sub_eq_add_neg]
  exact chainIn_add hc (chainIn_neg hd)

theorem chainIn_smul {k : ℕ} {X : Set E} (q : ℚ) {c : Chain k E} (hc : ChainIn X c) :
    ChainIn X (q • c) := by
  intro s hs t
  refine hc s ?_ t
  intro h
  apply hs
  rw [Finsupp.smul_apply, h, smul_zero]

theorem chainIn_single {k : ℕ} {X : Set E} (s : Simplex k E) (q : ℚ) (h : ∀ t, s t ∈ X) :
    ChainIn X (Finsupp.single s q) := by
  classical
  intro s' hs' t
  have e : s = s' := by
    by_contra e
    exact hs' (by simp [e])
  subst e
  exact h t

theorem boundary_single {k : ℕ} (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
  simp only [boundary, Finsupp.linearCombination_single]

/-- The cosimplicial identity for the coface maps `succAbove`. -/
theorem fin_succAbove_comm {m : ℕ} {i j : Fin (m + 2)} (H : i ≤ j) (x : Fin (m + 1)) :
    j.succ.succAbove (i.succAbove x) = i.castSucc.succAbove (j.succAbove x) := by
  dsimp [Fin.succAbove]
  rcases i with ⟨i, _⟩
  rcases j with ⟨j, _⟩
  rcases x with ⟨x, _⟩
  split_ifs <;> · simp at * <;> lia

theorem simplexFace_simplexFace {k : ℕ} (s : Simplex (k + 2) E) (i : Fin (k + 3))
    (j : Fin (k + 2)) :
    simplexFace (simplexFace s i) j =
      s.comp ⟨_root_.stdSimplex.map (i.succAbove ∘ j.succAbove),
        _root_.stdSimplex.continuous_map _⟩ := by
  ext t
  simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  exact congrArg (fun p => s p) (_root_.stdSimplex.map_comp_apply _ _ _)

theorem simplexFace_comm {k : ℕ} (s : Simplex (k + 2) E) {i j : Fin (k + 2)} (H : i ≤ j) :
    simplexFace (simplexFace s j.succ) i = simplexFace (simplexFace s i.castSucc) j := by
  have hf : (j.succ.succAbove ∘ i.succAbove) = (i.castSucc.succAbove ∘ j.succAbove) :=
    funext (fin_succAbove_comm H)
  rw [simplexFace_simplexFace, simplexFace_simplexFace, hf]

theorem boundary_key {k : ℕ} (s : Simplex (k + 2) E) :
    ∑ i : Fin (k + 3), ∑ j : Fin (k + 2),
      Finsupp.single (simplexFace (simplexFace s i) j)
        ((-1 : ℚ) ^ i.val * (-1 : ℚ) ^ j.val) = 0 := by
  classical
  simp only [← Finset.sum_product', Finset.univ_product_univ]
  let S : Finset (Fin (k + 3) × Fin (k + 2)) := Finset.univ.filter (fun p => p.1.val ≤ p.2.val)
  rw [← Finset.sum_add_sum_compl S, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij
    (fun p hp => (p.2.succ, p.1.castLT
      (Nat.lt_of_le_of_lt (Finset.mem_filter.mp hp).2 p.2.is_lt))) ?_ ?_ ?_ ?_
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
      Fin.val_succ, Fin.val_castLT]
    omega
  · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' h
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_castLT] at h ⊢
    constructor <;> omega
  · rintro ⟨a, b⟩ hq
    have h : b.val < a.val := by simpa [S] using hq
    refine ⟨(b.castSucc, a.pred ?_), ?_, ?_⟩
    · rintro rfl
      simp at h
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_pred]
      omega
    · exact Prod.ext (Fin.succ_pred a (by rintro rfl; simp at h)) (by simp)
  · rintro ⟨i, j⟩ hp
    have hij : i.val ≤ j.val := (Finset.mem_filter.mp hp).2
    have hc := simplexFace_comm s (i := i.castLT (Nat.lt_of_le_of_lt hij j.is_lt)) (j := j)
      (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_castLT]; exact hij))
    rw [Fin.castSucc_castLT] at hc
    try dsimp only
    rw [hc, ← Finsupp.single_neg]
    congr 1
    simp only [Fin.val_succ, Fin.val_castLT]
    ring

/-- Boundary of a boundary is zero. -/
theorem boundary_boundary (k : ℕ) (c : Chain (k + 2) E) : boundary k (boundary (k + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | single s q =>
    rw [boundary_single, map_smul, map_sum]
    have h0 : ∑ i : Fin (k + 3),
        boundary k (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val)) = 0 := by
      simp only [boundary_single, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
      exact boundary_key s
    rw [h0, smul_zero]

theorem isCycle_succ_iff {j : ℕ} (c : Chain (j + 1) E) : IsCycle c ↔ boundary j c = 0 :=
  Iff.rfl

theorem isCycle_deg_zero (c : Chain 0 E) : IsCycle c := trivial

theorem isCycle_zero {k : ℕ} : IsCycle (0 : Chain k E) := by
  cases k with
  | zero => trivial
  | succ j => exact (isCycle_succ_iff _).2 (map_zero _)

theorem isCycle_add {k : ℕ} {c d : Chain k E} (hc : IsCycle c) (hd : IsCycle d) :
    IsCycle (c + d) := by
  cases k with
  | zero => trivial
  | succ j =>
    rw [isCycle_succ_iff] at hc hd ⊢
    rw [map_add, hc, hd, add_zero]

theorem isCycle_neg {k : ℕ} {c : Chain k E} (hc : IsCycle c) : IsCycle (-c) := by
  cases k with
  | zero => trivial
  | succ j =>
    rw [isCycle_succ_iff] at hc ⊢
    rw [map_neg, hc, neg_zero]

theorem isCycle_sub {k : ℕ} {c d : Chain k E} (hc : IsCycle c) (hd : IsCycle d) :
    IsCycle (c - d) := by
  rw [sub_eq_add_neg]
  exact isCycle_add hc (isCycle_neg hd)

theorem isCycle_smul {k : ℕ} (q : ℚ) {c : Chain k E} (hc : IsCycle c) : IsCycle (q • c) := by
  cases k with
  | zero => trivial
  | succ j =>
    rw [isCycle_succ_iff] at hc ⊢
    rw [map_smul, hc, smul_zero]

theorem isCycle_boundary {k : ℕ} (b : Chain (k + 1) E) : IsCycle (boundary k b) := by
  cases k with
  | zero => trivial
  | succ j => exact (isCycle_succ_iff _).2 (boundary_boundary j b)

end ChainAPI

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

section SupportAPI

theorem projAlg_empty (n : ℕ) : ProjAlg n ∅ := by
  refine ⟨{1}, ?_, ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro x
    constructor
    · intro h
      exact absurd h (Set.notMem_empty x)
    · rintro ⟨z, _, _, h⟩
      have h1 := h 1 (Set.mem_singleton 1)
      simp at h1

theorem smallSupport_empty (n k : ℕ) : SmallSupport n k ∅ :=
  ⟨projAlg_empty n, fun _ _ => 0, fun _ _ hz => absurd hz (Set.notMem_empty _)⟩

theorem SmallSupport.mono {n k k' : ℕ} {Y : Set (HSpace n)} (h : SmallSupport n k Y)
    (hk : k ≤ k') : SmallSupport n k' Y := by
  obtain ⟨hY, L, hL⟩ := h
  refine ⟨hY, fun j => if hj : j.val < k + 1 then L ⟨j.val, hj⟩ else 0, ?_⟩
  intro z hz hzY
  obtain ⟨j, hj⟩ := hL z hz hzY
  refine ⟨⟨j.val, by omega⟩, ?_⟩
  simpa [j.is_lt] using hj

theorem SmallSupport.subset {n k : ℕ} {Y Y' : Set (HSpace n)} (h : SmallSupport n k Y)
    (hY' : ProjAlg n Y') (hs : Y' ⊆ Y) : SmallSupport n k Y' := by
  obtain ⟨_, L, hL⟩ := h
  exact ⟨hY', L, fun z hz hzY => hL z hz (hs hzY)⟩

end SupportAPI

section MainCases

/-- The conclusion of `main`, as a predicate. -/
def HodgeConcl (n k : ℕ) (X : Set (HSpace n)) (c : Chain (2 * k) (HSpace n)) : Prop :=
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

/-- Case 1: a null-homologous cycle (bounding a chain in X). Y = ∅, a = 0. -/
theorem hodgeConcl_of_boundary {n k : ℕ} {X : Set (HSpace n)} {c : Chain (2 * k) (HSpace n)}
    (b : Chain (2 * k + 1) (HSpace n)) (hbX : ChainIn X b) (hbc : boundary (2 * k) b = c) :
    HodgeConcl n k X c :=
  ⟨∅, Set.empty_subset _, smallSupport_empty n k, 0, chainIn_zero _, isCycle_zero, b, hbX,
    by rw [hbc, sub_zero]⟩

/-- Case 2: a cycle already carried by a small algebraic subset of X. a = c, b = 0. -/
theorem hodgeConcl_of_supported {n k : ℕ} {X Y : Set (HSpace n)} {c : Chain (2 * k) (HSpace n)}
    (hYX : Y ⊆ X) (hY : SmallSupport n k Y) (hcY : ChainIn Y c) (hc : IsCycle c) :
    HodgeConcl n k X c :=
  ⟨Y, hYX, hY, c, hcY, hc, 0, chainIn_zero _, by rw [map_zero, sub_self]⟩

/-- The conclusion only depends on the homology class of c in X. -/
theorem hodgeConcl_of_homologous {n k : ℕ} {X : Set (HSpace n)} {c c' : Chain (2 * k) (HSpace n)}
    (b : Chain (2 * k + 1) (HSpace n)) (hbX : ChainIn X b) (hbc : boundary (2 * k) b = c - c')
    (h : HodgeConcl n k X c') : HodgeConcl n k X c := by
  obtain ⟨Y, hYX, hY, a, haY, ha, b', hb'X, hb'⟩ := h
  refine ⟨Y, hYX, hY, a, haY, ha, b + b', chainIn_add hbX hb'X, ?_⟩
  rw [map_add, hbc, hb']
  abel

/-- `main` restated with `HodgeConcl` (definitional). -/
theorem main_iff_concl :
    (∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
      ∀ k : ℕ, k ≤ d →
      ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
      (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
      ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
        ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) ↔
    (∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
      ∀ k : ℕ, k ≤ d →
      ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
      (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
      HodgeConcl n k X c) := Iff.rfl

end MainCases

end OMA.S_wp_hodge_conjecture

#print axioms OMA.S_wp_hodge_conjecture.boundary_boundary
#print axioms OMA.S_wp_hodge_conjecture.hodgeConcl_of_homologous
#print axioms OMA.S_wp_hodge_conjecture.period_smul
#print axioms OMA.S_wp_hodge_conjecture.SmallSupport.mono
