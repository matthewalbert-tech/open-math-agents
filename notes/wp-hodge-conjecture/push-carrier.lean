import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Ring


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


end OMA.S_wp_hodge_conjecture

-- Parts 1-4 below are @Baseball6438's verified source (lefttosolve desk notes 458328, 458358, 458391,
-- 458432), copied verbatim (only the import lines removed) so that this scratch file compiles standalone.


/-!
# Hyperplanes avoiding a smooth projective variety

Credit: @Baseball6438. For a projective variety of complex dimension d, almost
every family of d+1 linear forms has no common projective zero on the variety.
We use the official projector and chart definitions and prove the resulting
top homological degree case for arbitrary rational cycles.
-/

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

/-- Countably many chart patches suffice. In each patch, the bad matrices form a null set. -/
theorem smoothProj_smallSupport {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmallSupport n d X := by
  classical
  obtain ⟨hAlg, _, hCharts⟩ := hX
  choose U V g h hu hv hxV himg hrest using fun x : X => hCharts x x.property
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
  let bad : Set (Rows n d) := ⋃ x ∈ T, ⋃ i : Fin (n + 1),
    recoverRows (g x) i '' patchDomain (U x) (g x) i
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro x _
    apply measure_iUnion_null
    intro i
    exact patch_image_null (hu x).1 ((hu x).2.1.restrictScalars ℝ) i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Rows n d)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z hz hzX
  by_contra! hzero
  have hall : projPt z ∈ ⋃ x, V x := mem_iUnion.mpr ⟨⟨_, hzX⟩, hxV ⟨_, hzX⟩⟩
  rw [← hcov] at hall
  obtain ⟨x, hx, hvz⟩ := mem_iUnion₂.mp hall
  obtain ⟨u, huu, he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt z := by
    have hz' : projPt z ∈ X ∩ V x := ⟨hzX, hvz⟩
    rw [← himg x] at hz'
    exact hz'
  have hw := ((hu x).2.2 u huu).1
  obtain ⟨i, hi⟩ : ∃ i, g x u i ≠ 0 := by
    by_contra! ha
    exact hw (funext ha)
  apply hL
  exact mem_iUnion₂.mpr ⟨x,hx, mem_iUnion.mpr ⟨i, row_in_patch huu i hi L
    (fun j => samePoint_preserves_zero hw he.symm (L j) (hzero j))⟩⟩

/-- In top degree the original cycle already has an algebraic support of the required size. -/
theorem topDegree {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (c : Chain (2*d) (HSpace n)) (hc : ChainIn X c) (hcy : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n d Y ∧
      ∃ a : Chain (2*d) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2*d+1) (HSpace n), ChainIn X b ∧ boundary (2*d) b = c - a := by
  refine ⟨X, Subset.rfl, smoothProj_smallSupport hX, c, hc, hcy, 0, ?_, ?_⟩
  · intro s hs
    exact (hs rfl).elim
  · simp

end OMA.HodgeTopSupport

/-!
## Smooth chains in arbitrary degree
-/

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

theorem smallSupport_of_algebraic_carrier {n k : ℕ} {c : Chain (2*k) (HSpace n)}
    (hc : IsSmoothChain c) (ha : ProjAlg n (carrier c)) : SmallSupport n k (carrier c) :=
  ⟨ha, (ae_avoids_carrier hc).exists⟩

/-- A smooth homologous representative with algebraic carrier gives the required support. -/
theorem homologousAlgebraicCarrier_witness {n k : ℕ} {X : Set (HSpace n)}
    (c a : Chain (2*k) (HSpace n)) (b : Chain (2*k+1) (HSpace n))
    (hin : ChainIn X a) (hs : IsSmoothChain a) (hcy : IsCycle a)
    (ha : ProjAlg n (carrier a)) (hb : ChainIn X b) (he : boundary (2*k) b = c-a) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a' : Chain (2*k) (HSpace n), ChainIn Y a' ∧ IsCycle a' ∧
        ∃ b' : Chain (2*k+1) (HSpace n), ChainIn X b' ∧ boundary (2*k) b' = c-a' := by
  refine ⟨carrier a, ?_, smallSupport_of_algebraic_carrier hs ha, a, ?_, hcy, b, hb, he⟩
  · rintro _ ⟨s, t, rfl⟩
    exact hin s.val (Finsupp.mem_support_iff.mp s.property) t
  · intro s h t
    exact ⟨⟨s, Finsupp.mem_support_iff.mpr h⟩, t, rfl⟩

end OMA.HodgeChainAvoidance

/-! ## hodge-lean2, P4: re-proof of @CoreTaxxe's desk note 463466.
The union of the carriers of two smooth degree-2k chains, both algebraic, satisfies `SmallSupport n k`:
one matrix of k+1 linear forms avoids both carriers (intersection of two full-measure sets). -/

namespace OMA.HodgeLean2

open Set MeasureTheory
open scoped BigOperators
open OMA.S_wp_hodge_conjecture OMA.HodgeTopSupport OMA.HodgeChainAvoidance

theorem projAlg_union2 {n : ℕ} {A B : Set (HSpace n)} (hA : ProjAlg n A) (hB : ProjAlg n B) :
    ProjAlg n (A ∪ B) := by
  obtain ⟨E₁, hE₁h, hE₁⟩ := hA
  obtain ⟨E₂, hE₂h, hE₂⟩ := hB
  refine ⟨{h | ∃ f ∈ E₁, ∃ g ∈ E₂, h = f * g}, ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨e₁, he₁⟩ := hE₁h f hf
    obtain ⟨e₂, he₂⟩ := hE₂h g hg
    exact ⟨e₁ + e₂, he₁.mul he₂⟩
  · intro x
    constructor
    · rintro (hx | hx)
      · obtain ⟨z, hz, rfl, h1⟩ := (hE₁ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, hf, g, _, rfl⟩
        rw [map_mul, h1 f hf, zero_mul]
      · obtain ⟨z, hz, rfl, h2⟩ := (hE₂ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, _, g, hg, rfl⟩
        rw [map_mul, h2 g hg, mul_zero]
    · rintro ⟨z, hz, rfl, hall⟩
      by_cases h1 : ∀ f ∈ E₁, MvPolynomial.eval z f = 0
      · exact Or.inl ((hE₁ _).mpr ⟨z, hz, rfl, h1⟩)
      · push_neg at h1
        obtain ⟨f, hf, hfz⟩ := h1
        refine Or.inr ((hE₂ _).mpr ⟨z, hz, rfl, fun g hg => ?_⟩)
        have hfg := hall (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul] at hfg
        exact (mul_eq_zero.mp hfg).resolve_left hfz

/-- P4: common hyperplanes for two smooth carriers. -/
theorem smallSupport_union_carrier {n k : ℕ} {a a' : Chain (2 * k) (HSpace n)}
    (ha : IsSmoothChain a) (ha' : IsSmoothChain a') (hA : ProjAlg n (carrier a))
    (hA' : ProjAlg n (carrier a')) : SmallSupport n k (carrier a ∪ carrier a') := by
  obtain ⟨L, h1, h2⟩ := ((ae_avoids_carrier ha).and (ae_avoids_carrier ha')).exists
  exact ⟨projAlg_union2 hA hA', L, fun z hz hzY => Or.elim hzY (h1 z hz) (h2 z hz)⟩

end OMA.HodgeLean2
