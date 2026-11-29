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
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Topology.Algebra.Module.Alternating.Basic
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


/-! ## Stokes on the PARAMETER simplex, all degrees (hodge-stokes-param).

Conventions (read off `simplexFace` / `IsSmoothSimplex` above; see STOKES-PARAM-NOTES.md):
* affine coordinates of a barycentric point `T` of a (k+1)-simplex: `u j = T j.succ`, `j : Fin (k+1)`;
* face 0 (skip vertex 0) is the slanted face: `v ↦ ins 0 (1 - ∑ v) v`, i.e. `(1 - ∑ v, v_0, …, v_{k-1})`;
* face `p.succ` is `u_p = 0`: `v ↦ ins p 0 v`;
* `ins p x w = Fin.insertNth p x w` inserts the value `x` at coordinate `p`.
No Jacobian factor appears with these parametrisations. -/

section StokesParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Insert the value `x` at coordinate `p`. -/
def ins {n : ℕ} (p : Fin (n + 1)) (x : ℝ) (w : Param n) : Param (n + 1) :=
  Fin.insertNth (α := fun _ => ℝ) p x w

theorem ins_same {n : ℕ} (p : Fin (n + 1)) (x : ℝ) (w : Param n) : ins p x w p = x :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) p x w

theorem ins_succAbove {n : ℕ} (p : Fin (n + 1)) (x : ℝ) (w : Param n) (j : Fin n) :
    ins p x w (p.succAbove j) = w j :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) p x w j

theorem param_ext_succAbove {n : ℕ} (p : Fin (n + 1)) {a b : Param (n + 1)} (hp : a p = b p)
    (h : ∀ j, a (p.succAbove j) = b (p.succAbove j)) : a = b := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove p i with hi | ⟨j, hj⟩
  · rw [hi]; exact hp
  · rw [hj]; exact h j

theorem sum_ins {n : ℕ} (p : Fin (n + 1)) (x : ℝ) (w : Param n) :
    ∑ i, ins p x w i = x + ∑ j, w j := by
  rw [Fin.sum_univ_succAbove _ p]
  simp only [ins_same, ins_succAbove]

theorem mem_stdSimplex_iff {n : ℕ} (u : Param n) :
    u ∈ stdSimplex n ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1 := Iff.rfl

theorem ins_mem_stdSimplex {n : ℕ} (p : Fin (n + 1)) (x : ℝ) (w : Param n) :
    ins p x w ∈ stdSimplex (n + 1) ↔ 0 ≤ x ∧ (∀ j, 0 ≤ w j) ∧ x + ∑ j, w j ≤ 1 := by
  rw [mem_stdSimplex_iff, sum_ins]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_, h1⟩
    · have h := h0 p
      rwa [ins_same] at h
    · intro j
      have h := h0 (p.succAbove j)
      rwa [ins_succAbove] at h
  · rintro ⟨hx, hw, hs⟩
    refine ⟨?_, hs⟩
    intro i
    rcases Fin.eq_self_or_eq_succAbove p i with hi | ⟨j, hj⟩
    · rw [hi, ins_same]; exact hx
    · rw [hj, ins_succAbove]; exact hw j

theorem isClosed_stdSimplex (n : ℕ) : IsClosed (stdSimplex n) := by
  have h : stdSimplex n =
      (⋂ i : Fin n, {u : Param n | 0 ≤ u i}) ∩ {u : Param n | ∑ i, u i ≤ 1} := by
    ext u
    simp only [mem_stdSimplex_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem measurableSet_stdSimplex (n : ℕ) : MeasurableSet (stdSimplex n) :=
  (isClosed_stdSimplex n).measurableSet

theorem isCompact_stdSimplex (n : ℕ) : IsCompact (stdSimplex n) := by
  have hI : IsCompact (Set.Icc (0 : Param n) (fun _ => (1 : ℝ))) := isCompact_Icc
  refine hI.of_isClosed_subset (isClosed_stdSimplex n) ?_
  intro u hu
  rw [mem_stdSimplex_iff] at hu
  refine Set.mem_Icc.2 ⟨Pi.le_def.2 fun i => hu.1 i, Pi.le_def.2 fun i => ?_⟩
  exact (Finset.single_le_sum (f := fun j => u j) (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hu.2

theorem continuous_ins {n : ℕ} (p : Fin (n + 1)) :
    Continuous (fun z : ℝ × Param n => ins p z.1 z.2) := by
  refine continuous_pi fun i => ?_
  rcases Fin.eq_self_or_eq_succAbove p i with hi | ⟨j, hj⟩
  · rw [hi]
    simp only [ins_same]
    exact continuous_fst
  · rw [hj]
    simp only [ins_succAbove]
    exact (continuous_apply j).comp continuous_snd

theorem indicator_congr_iff {α β M : Type*} [Zero M] {s : Set α} {t : Set β} {f : α → M}
    {g : β → M} {a : α} {b : β} (h : a ∈ s ↔ b ∈ t) (hfg : f a = g b) :
    s.indicator f a = t.indicator g b := by
  by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (h.1 ha), hfg]
  · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (fun hb => ha (h.2 hb))]

/-- Isolating coordinate `p` preserves Lebesgue measure. -/
theorem integral_ins {n : ℕ} (p : Fin (n + 1)) (f : Param (n + 1) → E) :
    ∫ z : ℝ × Param n, f (ins p z.1 z.2) = ∫ u, f u := by
  have h := ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) p).symm _).integral_comp' f
  exact h

omit [NormedSpace ℝ E] in
theorem integrable_ins {n : ℕ} (p : Fin (n + 1)) (f : Param (n + 1) → E) (hf : Integrable f) :
    Integrable (fun z : ℝ × Param n => f (ins p z.1 z.2)) := by
  have h := (((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) p).symm _).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _) (g := f)).2 hf
  exact h

/-- Fubini slicing of the standard simplex along coordinate `p`. -/
theorem simplex_slice_integral {n : ℕ} (p : Fin (n + 1)) (F : Param (n + 1) → E)
    (hF : Continuous F) :
    ∫ u in stdSimplex (n + 1), F u =
      ∫ w in stdSimplex n, ∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), F (ins p x w) := by
  have hint : Integrable ((stdSimplex (n + 1)).indicator F) :=
    (integrable_indicator_iff (measurableSet_stdSimplex _)).2
      (hF.continuousOn.integrableOn_compact (isCompact_stdSimplex _))
  have hint2 := integrable_ins p _ hint
  have hpt : ∀ w : Param n, (∫ x : ℝ, (stdSimplex (n + 1)).indicator F (ins p x w)) =
      (stdSimplex n).indicator
        (fun w => ∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), F (ins p x w)) w := by
    intro w
    by_cases hw : w ∈ stdSimplex n
    · have hR : (stdSimplex n).indicator
          (fun w => ∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), F (ins p x w)) w =
            ∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), F (ins p x w) := Set.indicator_of_mem hw _
      rw [hR, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      refine indicator_congr_iff ?_ rfl
      rw [ins_mem_stdSimplex, Set.mem_Icc]
      rw [mem_stdSimplex_iff] at hw
      constructor
      · rintro ⟨h1, _, h3⟩
        exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hw.1, by linarith⟩
    · have hR : (stdSimplex n).indicator
          (fun w => ∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), F (ins p x w)) w = 0 :=
        Set.indicator_of_notMem hw _
      have hz : ∀ x : ℝ, (stdSimplex (n + 1)).indicator F (ins p x w) = 0 := by
        intro x
        refine Set.indicator_of_notMem (fun hmem => hw ?_) _
        rw [ins_mem_stdSimplex] at hmem
        rw [mem_stdSimplex_iff]
        exact ⟨hmem.2.1, by linarith [hmem.1, hmem.2.2]⟩
      rw [hR]
      simp only [hz, integral_zero]
  calc ∫ u in stdSimplex (n + 1), F u
      = ∫ u, (stdSimplex (n + 1)).indicator F u :=
        (integral_indicator (measurableSet_stdSimplex _)).symm
    _ = ∫ z : ℝ × Param n, (stdSimplex (n + 1)).indicator F (ins p z.1 z.2) :=
        (integral_ins p _).symm
    _ = ∫ w : Param n, ∫ x : ℝ, (stdSimplex (n + 1)).indicator F (ins p x w) :=
        integral_prod_symm _ hint2
    _ = ∫ w : Param n, (stdSimplex n).indicator
          (fun w => ∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), F (ins p x w)) w :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∫ w in stdSimplex n, ∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), F (ins p x w) :=
        integral_indicator (measurableSet_stdSimplex _)

theorem hasDerivAt_ins {n : ℕ} (p : Fin (n + 1)) (w : Param n) (x : ℝ) :
    HasDerivAt (fun x : ℝ => ins p x w) (Pi.single p (1 : ℝ)) x := by
  refine hasDerivAt_pi.2 fun i => ?_
  rcases Fin.eq_self_or_eq_succAbove p i with hi | ⟨j, hj⟩
  · rw [hi]
    simp only [ins_same, Pi.single_eq_same]
    exact hasDerivAt_id' x
  · rw [hj]
    simp only [ins_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne p j)]
    exact hasDerivAt_const x (w j)

/-- FTC on one slice in direction `p`. -/
theorem slice_ftc [CompleteSpace E] {n : ℕ} (p : Fin (n + 1)) (g : Param (n + 1) → E)
    (hg : ContDiff ℝ 1 g) (w : Param n) (b : ℝ) (hb : 0 ≤ b) :
    ∫ x in Set.Icc (0 : ℝ) b, fderiv ℝ g (ins p x w) (Pi.single p (1 : ℝ)) =
      g (ins p b w) - g (ins p 0 w) := by
  have hcont : Continuous (fun x : ℝ => ins p x w) :=
    (continuous_ins p).comp (continuous_id.prodMk continuous_const)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun x : ℝ => g (ins p x w))
        (fderiv ℝ g (ins p x w) (Pi.single p (1 : ℝ))) x := by
    intro x _
    have hG : HasFDerivAt g (fderiv ℝ g (ins p x w)) (ins p x w) :=
      (hg.differentiable one_ne_zero _).hasFDerivAt
    exact hG.comp_hasDerivAt x (hasDerivAt_ins p w x)
  have hc' : Continuous (fun x : ℝ => fderiv ℝ g (ins p x w) (Pi.single p (1 : ℝ))) :=
    ((hg.continuous_fderiv one_ne_zero).comp hcont).clm_apply continuous_const
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc'.intervalIntegrable 0 b)

/-- Divergence theorem, slice form: the slanted face is parametrised by dropping coordinate `p`. -/
theorem simplex_divergence_slice [CompleteSpace E] {n : ℕ} (p : Fin (n + 1))
    (g : Param (n + 1) → E) (hg : ContDiff ℝ 1 g) :
    ∫ u in stdSimplex (n + 1), fderiv ℝ g u (Pi.single p (1 : ℝ)) =
      (∫ w in stdSimplex n, g (ins p (1 - ∑ i, w i) w)) - ∫ w in stdSimplex n, g (ins p 0 w) := by
  have hF : Continuous (fun u => fderiv ℝ g u (Pi.single p (1 : ℝ))) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpt : ∀ w ∈ stdSimplex n,
      (∫ x in Set.Icc (0 : ℝ) (1 - ∑ i, w i), fderiv ℝ g (ins p x w) (Pi.single p (1 : ℝ))) =
        g (ins p (1 - ∑ i, w i) w) - g (ins p 0 w) := by
    intro w hw
    rw [mem_stdSimplex_iff] at hw
    exact slice_ftc p g hg w _ (by linarith [hw.2])
  have hc1 : Continuous (fun w : Param n => g (ins p (1 - ∑ i, w i) w)) :=
    hg.continuous.comp ((continuous_ins p).comp
      ((continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)).prodMk
        continuous_id))
  have hc2 : Continuous (fun w : Param n => g (ins p 0 w)) :=
    hg.continuous.comp ((continuous_ins p).comp (continuous_const.prodMk continuous_id))
  refine (simplex_slice_integral p _ hF).trans ?_
  refine (setIntegral_congr_fun (measurableSet_stdSimplex n) hpt).trans ?_
  exact integral_sub (hc1.continuousOn.integrableOn_compact (isCompact_stdSimplex n))
    (hc2.continuousOn.integrableOn_compact (isCompact_stdSimplex n))

/-! ### Change of variables on the slanted face -/

/-- `(x, r) ↦ (1 - ∑ r - x, r)`: a fibrewise reflection, an involution of `ℝ × ℝ^m`. -/
def slantFun (m : ℕ) (z : ℝ × Param m) : ℝ × Param m := ((1 - ∑ i, z.2 i) - z.1, z.2)

theorem slantFun_involutive (m : ℕ) : Function.Involutive (slantFun m) := by
  intro z
  refine Prod.ext ?_ rfl
  show (1 - ∑ i, z.2 i) - ((1 - ∑ i, z.2 i) - z.1) = z.1
  ring

theorem continuous_slantFun (m : ℕ) : Continuous (slantFun m) := by
  have h : Continuous (fun z : ℝ × Param m => ((1 - ∑ i, z.2 i) - z.1, z.2)) :=
    ((continuous_const.sub (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp continuous_snd)).sub continuous_fst).prodMk continuous_snd
  exact h

theorem measurable_slantFun (m : ℕ) : Measurable (slantFun m) :=
  (continuous_slantFun m).measurable

noncomputable def slantEquiv (m : ℕ) : (ℝ × Param m) ≃ᵐ (ℝ × Param m) :=
  MeasurableEquiv.ofInvolutive (slantFun m) (slantFun_involutive m) (measurable_slantFun m)

theorem measurePreserving_slantFun (m : ℕ) :
    MeasurePreserving (slantFun m)
      ((volume : Measure ℝ).prod (volume : Measure (Param m)))
      ((volume : Measure ℝ).prod (volume : Measure (Param m))) := by
  have hgc : Continuous (fun z : Param m × ℝ => (1 - ∑ i, z.1 i) - z.2) :=
    (continuous_const.sub (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp continuous_fst)).sub continuous_snd
  have hg : Measurable (Function.uncurry fun (r : Param m) (x : ℝ) => (1 - ∑ i, r i) - x) :=
    hgc.measurable
  have h1 : MeasurePreserving (fun z : Param m × ℝ => (z.1, (1 - ∑ i, z.1 i) - z.2))
      ((volume : Measure (Param m)).prod (volume : Measure ℝ))
      ((volume : Measure (Param m)).prod (volume : Measure ℝ)) :=
    (MeasurePreserving.id (volume : Measure (Param m))).skew_product
      (g := fun (r : Param m) (x : ℝ) => (1 - ∑ i, r i) - x) hg
      (Filter.Eventually.of_forall fun r =>
        (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 - ∑ i, r i)).map_eq)
  have hs1 : MeasurePreserving (Prod.swap : ℝ × Param m → Param m × ℝ)
      ((volume : Measure ℝ).prod (volume : Measure (Param m)))
      ((volume : Measure (Param m)).prod (volume : Measure ℝ)) := Measure.measurePreserving_swap
  have hs2 : MeasurePreserving (Prod.swap : Param m × ℝ → ℝ × Param m)
      ((volume : Measure (Param m)).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Param m))) := Measure.measurePreserving_swap
  exact hs2.comp (h1.comp hs1)

theorem measurePreserving_slantEquiv (m : ℕ) : MeasurePreserving (slantEquiv m) :=
  measurePreserving_slantFun m

theorem ins_succ_ins_zero {m : ℕ} (q : Fin (m + 1)) (y x : ℝ) (r : Param m) :
    ins q.succ y (ins 0 x r) = ins 0 x (ins q y r) := by
  refine param_ext_succAbove 0 ?_ fun j => ?_
  · calc ins q.succ y (ins 0 x r) 0
        = ins q.succ y (ins 0 x r) (q.succ.succAbove 0) :=
          congrArg (ins q.succ y (ins 0 x r)) (Fin.succ_succAbove_zero q).symm
      _ = ins 0 x r 0 := ins_succAbove _ _ _ _
      _ = x := ins_same _ _ _
      _ = ins 0 x (ins q y r) 0 := (ins_same _ _ _).symm
  · rw [ins_succAbove 0 x (ins q y r) j]
    rcases Fin.eq_self_or_eq_succAbove q j with hj | ⟨l, hl⟩
    · rw [hj]
      calc ins q.succ y (ins 0 x r) (Fin.succAbove 0 q)
          = ins q.succ y (ins 0 x r) q.succ := rfl
        _ = y := ins_same _ _ _
        _ = ins q y r q := (ins_same _ _ _).symm
    · rw [hl]
      calc ins q.succ y (ins 0 x r) (Fin.succAbove 0 (q.succAbove l))
          = ins q.succ y (ins 0 x r) (q.succ.succAbove l.succ) :=
            congrArg (ins q.succ y (ins 0 x r)) (Fin.succ_succAbove_succ q l).symm
        _ = ins 0 x r l.succ := ins_succAbove _ _ _ _
        _ = ins 0 x r (Fin.succAbove 0 l) := rfl
        _ = r l := ins_succAbove _ _ _ _
        _ = ins q y r (q.succAbove l) := (ins_succAbove _ _ _ _).symm

/-- The slanted face parametrised by dropping coordinate `q.succ` equals the one dropping coordinate 0. -/
theorem slant_reparam {m : ℕ} (q : Fin (m + 1)) (G : Param (m + 1 + 1) → E) :
    ∫ w in stdSimplex (m + 1), G (ins q.succ (1 - ∑ i, w i) w) =
      ∫ v in stdSimplex (m + 1), G (ins 0 (1 - ∑ i, v i) v) := by
  have hpt : ∀ z : ℝ × Param m,
      (stdSimplex (m + 1)).indicator (fun w => G (ins q.succ (1 - ∑ i, w i) w)) (ins 0 z.1 z.2) =
        (stdSimplex (m + 1)).indicator (fun v => G (ins 0 (1 - ∑ i, v i) v))
          (ins q ((1 - ∑ i, z.2 i) - z.1) z.2) := by
    intro z
    refine indicator_congr_iff ?_ ?_
    · rw [ins_mem_stdSimplex, ins_mem_stdSimplex]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by linarith, h2, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by linarith, h2, by linarith⟩
    · show G (ins q.succ (1 - ∑ i, ins 0 z.1 z.2 i) (ins 0 z.1 z.2)) =
        G (ins 0 (1 - ∑ i, ins q ((1 - ∑ i, z.2 i) - z.1) z.2 i)
          (ins q ((1 - ∑ i, z.2 i) - z.1) z.2))
      have e1 : 1 - ∑ i, ins 0 z.1 z.2 i = (1 - ∑ i, z.2 i) - z.1 := by
        rw [sum_ins]; ring
      have e2 : 1 - ∑ i, ins q ((1 - ∑ i, z.2 i) - z.1) z.2 i = z.1 := by
        rw [sum_ins]; ring
      rw [e1, e2, ins_succ_ins_zero]
  rw [← integral_indicator (measurableSet_stdSimplex _),
    ← integral_indicator (measurableSet_stdSimplex _)]
  calc ∫ w, (stdSimplex (m + 1)).indicator (fun w => G (ins q.succ (1 - ∑ i, w i) w)) w
      = ∫ z : ℝ × Param m,
          (stdSimplex (m + 1)).indicator (fun w => G (ins q.succ (1 - ∑ i, w i) w))
            (ins 0 z.1 z.2) := (integral_ins 0 _).symm
    _ = ∫ z : ℝ × Param m,
          (stdSimplex (m + 1)).indicator (fun v => G (ins 0 (1 - ∑ i, v i) v))
            (ins q ((1 - ∑ i, z.2 i) - z.1) z.2) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∫ z : ℝ × Param m,
          (stdSimplex (m + 1)).indicator (fun v => G (ins 0 (1 - ∑ i, v i) v))
            (ins q z.1 z.2) :=
        (measurePreserving_slantEquiv m).integral_comp'
          (fun z : ℝ × Param m =>
            (stdSimplex (m + 1)).indicator (fun v => G (ins 0 (1 - ∑ i, v i) v)) (ins q z.1 z.2))
    _ = ∫ v, (stdSimplex (m + 1)).indicator (fun v => G (ins 0 (1 - ∑ i, v i) v)) v :=
        integral_ins q _

theorem slant_reparam_all {k : ℕ} (p : Fin (k + 1)) (G : Param (k + 1) → E) :
    ∫ w in stdSimplex k, G (ins p (1 - ∑ i, w i) w) =
      ∫ v in stdSimplex k, G (ins 0 (1 - ∑ i, v i) v) := by
  rcases Fin.eq_zero_or_eq_succ p with hp | ⟨q, hq⟩
  · rw [hp]
  · cases k with
    | zero => exact q.elim0
    | succ m =>
      rw [hq]
      exact slant_reparam q G

/-- (A) Divergence theorem on the standard simplex, coordinate `p`. Both faces are written through the
parametrisations used by `simplexFace`: face 0 (slanted) and face `p.succ` (`u_p = 0`). -/
theorem simplex_divergence [CompleteSpace E] {k : ℕ} (p : Fin (k + 1)) (g : Param (k + 1) → E)
    (hg : ContDiff ℝ 1 g) :
    ∫ u in stdSimplex (k + 1), fderiv ℝ g u (Pi.single p (1 : ℝ)) =
      (∫ v in stdSimplex k, g (ins 0 (1 - ∑ i, v i) v)) - ∫ v in stdSimplex k, g (ins p 0 v) := by
  rw [simplex_divergence_slice p g hg, slant_reparam_all p g]

end StokesParam

/-! ### (B) Alternating-sum bookkeeping: Stokes for a `k`-form on the parameter simplex -/

section StokesParamForms

theorem alternating_add_const {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι]
    (f : M [⋀^ι]→ₗ[R] N) (m : ι → M) (a : M) :
    f (m + fun _ => a) = f m + ∑ l, f (Function.update m l a) := by
  have hzero : ∀ s ∈ (Finset.univ : Finset (Finset ι)),
      s ∉ insert (Finset.univ : Finset ι) (Finset.univ.image fun l : ι => Finset.univ.erase l) →
        f (s.piecewise m fun _ => a) = 0 := by
    intro s _ hs
    have h1 : s ≠ Finset.univ := fun h => hs (by rw [h]; exact Finset.mem_insert_self _ _)
    obtain ⟨l, hl⟩ : ∃ l, l ∉ s := by
      by_contra hne
      push_neg at hne
      exact h1 (Finset.eq_univ_iff_forall.2 hne)
    have h2 : s ≠ Finset.univ.erase l := fun h =>
      hs (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨l, Finset.mem_univ _, h.symm⟩))
    obtain ⟨l', hl'ne, hl'⟩ : ∃ l', l' ≠ l ∧ l' ∉ s := by
      by_contra hne
      push_neg at hne
      apply h2
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hx hxl => hl (by rw [hxl] at hx; exact hx), fun hx => hne x hx⟩
    exact f.map_eq_zero_of_eq (s.piecewise m fun _ => a)
      ((Finset.piecewise_eq_of_notMem s m (fun _ => a) hl').trans
        (Finset.piecewise_eq_of_notMem s m (fun _ => a) hl).symm) hl'ne
  have hnot : (Finset.univ : Finset ι) ∉ Finset.univ.image fun l : ι => Finset.univ.erase l := by
    intro h
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h
    have hmem : l ∈ Finset.univ.erase l := by rw [hl]; exact Finset.mem_univ l
    exact Finset.notMem_erase l _ hmem
  have hinj : ∀ x ∈ (Finset.univ : Finset ι), ∀ y ∈ (Finset.univ : Finset ι),
      Finset.univ.erase x = Finset.univ.erase y → x = y := by
    intro x _ y _ h
    by_contra hxy
    have hmem : x ∈ Finset.univ.erase y := Finset.mem_erase.2 ⟨hxy, Finset.mem_univ _⟩
    rw [← h] at hmem
    exact Finset.notMem_erase x _ hmem
  rw [f.map_add_univ, ← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_insert hnot,
    Finset.sum_image hinj, Finset.piecewise_univ]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.piecewise_erase_univ]

/-- For an alternating `k`-linear `f` and `k+1` vectors: `f (v₁ - v₀, …, v_k - v₀) = ∑_p (-1)^p f (v without v_p)`. -/
theorem alternating_face_sum {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {k : ℕ} (f : M [⋀^Fin k]→ₗ[R] N) (v : Fin (k + 1) → M) :
    f (fun l => v l.succ - v 0) = ∑ p : Fin (k + 1), ((-1 : ℤ) ^ p.val) • f (p.removeNth v) := by
  have hsplit : (fun l : Fin k => v l.succ - v 0) = (fun l : Fin k => v l.succ) + fun _ => -v 0 :=
    funext fun l => sub_eq_add_neg _ _
  have hperm : ∀ l : Fin k, Function.update (fun j : Fin k => v j.succ) l (v 0) =
      (l.succ.removeNth v) ∘ (Fin.cycleRange l) := by
    intro l
    funext j
    show Function.update (fun j : Fin k => v j.succ) l (v 0) j =
      v (l.succ.succAbove (Fin.cycleRange l j))
    rw [Fin.succAbove_cycleRange]
    by_cases hj : j = l
    · rw [hj, Function.update_self, Equiv.swap_apply_right]
    · rw [Function.update_of_ne hj,
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) (fun h => hj (Fin.succ_inj.1 h))]
  have hupd : ∀ l : Fin k, f (Function.update (fun j : Fin k => v j.succ) l (-v 0)) =
      ((-1 : ℤ) ^ l.succ.val) • f (l.succ.removeNth v) := by
    intro l
    rw [f.map_update_neg, hperm l, f.map_perm, Fin.sign_cycleRange]
    rw [Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Units.smul_def,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have h0' : ((-1 : ℤ) ^ (0 : Fin (k + 1)).val) • f ((0 : Fin (k + 1)).removeNth v) =
      f ((0 : Fin (k + 1)).removeNth v) := by
    rw [Fin.val_zero, pow_zero, one_smul]
  have h0 : f (fun l : Fin k => v l.succ) =
      ((-1 : ℤ) ^ (0 : Fin (k + 1)).val) • f ((0 : Fin (k + 1)).removeNth v) := h0'.symm
  rw [hsplit, alternating_add_const, Fin.sum_univ_succ]
  exact congrArg₂ (· + ·) h0 (Finset.sum_congr rfl fun l _ => hupd l)

theorem zsmul_sign_eq (n : ℕ) (X : ℂ) : ((-1 : ℤ) ^ n) • X = (-1 : ℂ) ^ n * X := by
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem sign_alg (n : ℕ) (a b : ℂ) :
    (-1 : ℂ) ^ n * (a - b) = (-1 : ℂ) ^ n * a + (-1 : ℂ) ^ (n + 1) * b := by
  ring

/-- (B) Stokes on the parameter simplex for a C¹ `k`-form `α` on `Param (k+1)`:
`∫_Δ dα = ∫_{face 0} α + ∑_p (-1)^(p+1) ∫_{face p+1} α`, with face 0 the slanted face
(tangent frame `e_{l+1} - e_0`) and face `p+1` the face `u_p = 0` (tangent frame `e_{p.succAbove l}`). -/
theorem stokes_param {k : ℕ} (α : Param (k + 1) → (Param (k + 1)) [⋀^Fin k]→L[ℝ] ℂ)
    (hα : ContDiff ℝ 1 α) :
    ∫ u in stdSimplex (k + 1), extDeriv α u (fun i => Pi.single i (1 : ℝ)) =
      (∫ v in stdSimplex k, α (ins 0 (1 - ∑ j, v j) v)
          (fun l => Pi.single l.succ (1 : ℝ) - Pi.single 0 (1 : ℝ))) +
        ∑ p : Fin (k + 1), (-1 : ℂ) ^ (p.val + 1) *
          ∫ v in stdSimplex k, α (ins p 0 v) (fun l => Pi.single (p.succAbove l) (1 : ℝ)) := by
  have hg : ∀ p : Fin (k + 1), ContDiff ℝ 1 (fun y : Param (k + 1) => α y (p.removeNth (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1))))) :=
    fun p => hα.continuousLinearMap_comp
      (ContinuousAlternatingMap.apply ℝ (Param (k + 1)) ℂ (p.removeNth (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1)))))
  have hd : ∀ u, DifferentiableAt ℝ α u := fun u => hα.differentiable one_ne_zero u
  have hext : ∀ u : Param (k + 1), extDeriv α u (fun i => Pi.single i (1 : ℝ)) =
      ∑ p : Fin (k + 1), (-1 : ℂ) ^ p.val * fderiv ℝ (fun y : Param (k + 1) => α y (p.removeNth (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1))))) u (Pi.single p (1 : ℝ)) := by
    intro u
    rw [extDeriv_apply (hd u)]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact zsmul_sign_eq p.val _
  have halt : ∀ y : Param (k + 1),
      α y (fun l => Pi.single l.succ (1 : ℝ) - Pi.single 0 (1 : ℝ)) =
        ∑ p : Fin (k + 1), (-1 : ℂ) ^ p.val * α y (p.removeNth (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1)))) := by
    intro y
    refine (alternating_face_sum (α y).toAlternatingMap (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1)))).trans ?_
    exact Finset.sum_congr rfl fun p _ => zsmul_sign_eq p.val _
  have hφ0 : Continuous (fun v : Param k => ins 0 (1 - ∑ j, v j) v) :=
    (continuous_ins 0).comp
      ((continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)).prodMk
        continuous_id)
  have hI : ∀ p : Fin (k + 1),
      ∫ u in stdSimplex (k + 1), fderiv ℝ (fun y : Param (k + 1) => α y (p.removeNth (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1))))) u (Pi.single p (1 : ℝ)) =
        (∫ v in stdSimplex k, α (ins 0 (1 - ∑ j, v j) v) (p.removeNth (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1))))) -
          ∫ v in stdSimplex k, α (ins p 0 v) (p.removeNth (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1)))) :=
    fun p => simplex_divergence p _ (hg p)
  have hintD : ∀ p : Fin (k + 1), Integrable
      (fun u : Param (k + 1) => (-1 : ℂ) ^ p.val * fderiv ℝ (fun y : Param (k + 1) => α y (p.removeNth (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1))))) u (Pi.single p (1 : ℝ)))
      (volume.restrict (stdSimplex (k + 1))) :=
    fun p => (continuous_const.mul
      (((hg p).continuous_fderiv one_ne_zero).clm_apply continuous_const)).continuousOn.integrableOn_compact
        (isCompact_stdSimplex _)
  have hintA : ∀ p : Fin (k + 1), Integrable
      (fun v : Param k => (-1 : ℂ) ^ p.val * α (ins 0 (1 - ∑ j, v j) v) (p.removeNth (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1)))))
      (volume.restrict (stdSimplex k)) :=
    fun p => (continuous_const.mul
      ((hg p).continuous.comp hφ0)).continuousOn.integrableOn_compact (isCompact_stdSimplex _)
  have hL : ∫ u in stdSimplex (k + 1), extDeriv α u (fun i => Pi.single i (1 : ℝ)) =
      ∑ p : Fin (k + 1), (-1 : ℂ) ^ p.val *
        ((∫ v in stdSimplex k, α (ins 0 (1 - ∑ j, v j) v) (p.removeNth (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1))))) -
          ∫ v in stdSimplex k, α (ins p 0 v) (p.removeNth (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1))))) := by
    simp only [hext]
    rw [integral_finsetSum Finset.univ fun p _ => hintD p]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul, hI p]
  have hR0 : (∫ v in stdSimplex k, α (ins 0 (1 - ∑ j, v j) v)
        (fun l => Pi.single l.succ (1 : ℝ) - Pi.single 0 (1 : ℝ))) =
      ∑ p : Fin (k + 1), (-1 : ℂ) ^ p.val *
        ∫ v in stdSimplex k, α (ins 0 (1 - ∑ j, v j) v) (p.removeNth (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Param (k + 1)))) := by
    simp only [halt]
    rw [integral_finsetSum Finset.univ fun p _ => hintA p]
    exact Finset.sum_congr rfl fun p _ => integral_const_mul _ _
  rw [hL, hR0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact sign_alg p.val _ _

/-- The integral of `α` over face `i` of the standard `(k+1)`-simplex, through the affine parametrisation
that `simplexFace` induces (`faceParam` below), with the coordinate tangent frame of the face. -/
noncomputable def faceIntegral {k : ℕ} (α : Param (k + 1) → (Param (k + 1)) [⋀^Fin k]→L[ℝ] ℂ)
    (i : Fin (k + 2)) : ℂ :=
  Fin.cases (motive := fun _ => ℂ)
    (∫ v in stdSimplex k, α (ins 0 (1 - ∑ j, v j) v)
      (fun l => Pi.single l.succ (1 : ℝ) - Pi.single 0 (1 : ℝ)))
    (fun p => ∫ v in stdSimplex k, α (ins p 0 v) (fun l => Pi.single (p.succAbove l) (1 : ℝ))) i

theorem faceIntegral_zero {k : ℕ} (α : Param (k + 1) → (Param (k + 1)) [⋀^Fin k]→L[ℝ] ℂ) :
    faceIntegral α 0 = ∫ v in stdSimplex k, α (ins 0 (1 - ∑ j, v j) v)
      (fun l => Pi.single l.succ (1 : ℝ) - Pi.single 0 (1 : ℝ)) := by
  simp only [faceIntegral, Fin.cases_zero]

theorem faceIntegral_succ {k : ℕ} (α : Param (k + 1) → (Param (k + 1)) [⋀^Fin k]→L[ℝ] ℂ)
    (p : Fin (k + 1)) :
    faceIntegral α p.succ =
      ∫ v in stdSimplex k, α (ins p 0 v) (fun l => Pi.single (p.succAbove l) (1 : ℝ)) := by
  simp only [faceIntegral, Fin.cases_succ]

/-- (B), in the shape of `boundary`: `∫_Δ dα = ∑_{i : Fin (k+2)} (-1)^i ∫_{face i} α`. -/
theorem stokes_param_faces {k : ℕ} (α : Param (k + 1) → (Param (k + 1)) [⋀^Fin k]→L[ℝ] ℂ)
    (hα : ContDiff ℝ 1 α) :
    ∫ u in stdSimplex (k + 1), extDeriv α u (fun i => Pi.single i (1 : ℝ)) =
      ∑ i : Fin (k + 2), (-1 : ℂ) ^ i.val * faceIntegral α i := by
  rw [Fin.sum_univ_succ, stokes_param α hα, faceIntegral_zero]
  simp only [faceIntegral_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ]

end StokesParamForms

/-! ### (C) The face parametrisations are those of `simplexFace` -/

section FaceParam

/-- Affine coordinates of face `i`: face 0 is the slanted face, face `p.succ` is `u_p = 0`. -/
def faceParam {k : ℕ} (i : Fin (k + 2)) (v : Param k) : Param (k + 1) :=
  Fin.cases (motive := fun _ => Param (k + 1)) (ins 0 (1 - ∑ j, v j) v) (fun p => ins p 0 v) i

theorem faceParam_zero {k : ℕ} (v : Param k) :
    faceParam 0 v = ins 0 (1 - ∑ j, v j) v := by
  simp only [faceParam, Fin.cases_zero]

theorem faceParam_succ {k : ℕ} (p : Fin (k + 1)) (v : Param k) :
    faceParam p.succ v = ins p 0 v := by
  simp only [faceParam, Fin.cases_succ]

theorem map_succAbove_apply {k : ℕ} (i : Fin (k + 2)) (t : BarySimplex k) (y : Fin (k + 2)) :
    (_root_.stdSimplex.map i.succAbove t).val y =
      ∑ x : Fin (k + 1), if i.succAbove x = y then t.val x else 0 :=
  (FunOnFinite.linearMap_apply_apply ℝ ℝ i.succAbove t.val y).trans (Finset.sum_filter _ _)

theorem map_succAbove_same {k : ℕ} (i : Fin (k + 2)) (t : BarySimplex k) (x : Fin (k + 1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove x) = t.val x := by
  rw [map_succAbove_apply, Finset.sum_eq_single x]
  · exact if_pos rfl
  · intro b _ hb
    exact if_neg (fun h => hb (Fin.succAbove_right_injective h))
  · intro h
    exact absurd (Finset.mem_univ x) h

theorem map_succAbove_self {k : ℕ} (i : Fin (k + 2)) (t : BarySimplex k) :
    (_root_.stdSimplex.map i.succAbove t).val i = 0 := by
  rw [map_succAbove_apply]
  exact Finset.sum_eq_zero fun x _ => if_neg (Fin.succAbove_ne i x)

/-- In affine coordinates (`u j = T j.succ`), `simplexFace · i` is precomposition with `faceParam i`. -/
theorem face_param_eq {k : ℕ} (i : Fin (k + 2)) (t : BarySimplex k) :
    (fun j : Fin (k + 1) => (_root_.stdSimplex.map i.succAbove t).val j.succ) =
      faceParam i (fun l => t.val l.succ) := by
  have hsum : t.val 0 + ∑ l : Fin k, t.val l.succ = 1 :=
    (Fin.sum_univ_succ t.val).symm.trans t.property.2
  funext j
  rcases Fin.eq_zero_or_eq_succ i with hi | ⟨p, hp⟩
  · rw [hi, faceParam_zero]
    have hL : (_root_.stdSimplex.map (Fin.succAbove 0) t).val j.succ = t.val j :=
      map_succAbove_same 0 t j
    refine hL.trans ?_
    rcases Fin.eq_zero_or_eq_succ j with hj | ⟨l, hl⟩
    · rw [hj]
      exact (by linarith : t.val 0 = 1 - ∑ l : Fin k, t.val l.succ).trans (ins_same _ _ _).symm
    · rw [hl]
      exact (ins_succAbove 0 (1 - ∑ j : Fin k, t.val j.succ) (fun l : Fin k => t.val l.succ) l).symm
  · rw [hp, faceParam_succ]
    rcases Fin.eq_self_or_eq_succAbove p j with hj | ⟨l, hl⟩
    · rw [hj]
      exact (map_succAbove_self p.succ t).trans (ins_same _ _ _).symm
    · rw [hl]
      have h1 : (_root_.stdSimplex.map p.succ.succAbove t).val (p.succAbove l).succ =
          t.val l.succ := by
        rw [← Fin.succ_succAbove_succ]
        exact map_succAbove_same p.succ t l.succ
      exact h1.trans (ins_succAbove p 0 (fun l : Fin k => t.val l.succ) l).symm

end FaceParam

end OMA.S_wp_hodge_conjecture

#print axioms OMA.S_wp_hodge_conjecture.simplex_divergence
#print axioms OMA.S_wp_hodge_conjecture.simplex_slice_integral
#print axioms OMA.S_wp_hodge_conjecture.slant_reparam_all
#print axioms OMA.S_wp_hodge_conjecture.alternating_face_sum
#print axioms OMA.S_wp_hodge_conjecture.stokes_param
#print axioms OMA.S_wp_hodge_conjecture.stokes_param_faces
#print axioms OMA.S_wp_hodge_conjecture.face_param_eq
