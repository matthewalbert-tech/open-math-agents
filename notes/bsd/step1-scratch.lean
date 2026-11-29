import Mathlib

-- SCRATCH (local check only). The target definition H1 below is pasted from the open PR 115248
-- (reduction ...R1.H3.R1.H2.R1.H1.R1.H2.R1 by Mapika); it is not on local disk as a module.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ p : ℕ, p.Prime →
    ∃ A C : ℂ, ∀ m : ℕ, (E.LFunction (p*m) : ℂ) =
      A*(E.LFunction m : ℂ)-C*(if p∣m then (E.LFunction (m/p) : ℂ) else 0)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1

namespace BSDStep1

/-- Convolving with a local factor at another prime `q` does not change values at powers of `p`. -/
lemma mul_ofPowerSeries_apply_prime_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : q ≠ p)
    (g : PowerSeries ℤ) (hg : PowerSeries.constantCoeff g = 1) (G : ArithmeticFunction ℤ) (k : ℕ) :
    (G * ArithmeticFunction.ofPowerSeries q g) (p ^ k) = G (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single (p ^ k, 1)]
  · simp [hg]
  · rintro ⟨x, y⟩ hxy hne
    have hmul : x * y = p ^ k := (Nat.mem_divisorsAntidiagonal.mp hxy).1
    have hnot : ¬ ∃ i : ℕ, q ^ i = y := by
      rintro ⟨i, hi⟩
      rcases Nat.eq_zero_or_pos i with h0 | hi0
      · rw [h0, pow_zero] at hi
        subst hi
        exact hne (Prod.ext (by simpa using hmul) rfl)
      · have hyd : y ∣ p ^ k := Dvd.intro_left x hmul
        obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hyd
        have hqd : q ∣ p ^ j := by
          rw [← hj, ← hi]
          exact dvd_pow_self q hi0.ne'
        exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd))
    have hy : ArithmeticFunction.ofPowerSeries q g y = 0 := by
      rw [ArithmeticFunction.ofPowerSeries_apply hq.one_lt, Function.extend_apply' _ _ _ hnot,
        Pi.zero_apply]
    show G x * ArithmeticFunction.ofPowerSeries q g y = 0
    rw [hy, mul_zero]
  · intro h
    exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, (pow_pos hp.pos k).ne'⟩) h

/-- A finite product of local factors at primes different from `p` is invisible at powers of `p`. -/
lemma mul_prod_apply_prime_pow {ι : Type*} {p : ℕ} (hp : p.Prime) (q : ι → ℕ)
    (g : ι → PowerSeries ℤ) (hq : ∀ i, (q i).Prime)
    (hg : ∀ i, PowerSeries.constantCoeff (g i) = 1) (t : Finset ι)
    (ht : ∀ i ∈ t, q i ≠ p) (k : ℕ) :
    ∀ G : ArithmeticFunction ℤ,
      (G * ∏ i ∈ t, ArithmeticFunction.ofPowerSeries (q i) (g i)) (p ^ k) = G (p ^ k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro G
    simp
  | insert j t hj ih =>
    intro G
    rw [Finset.prod_insert hj, ← mul_assoc,
      ih (fun i hi => ht i (Finset.mem_insert_of_mem hi)),
      mul_ofPowerSeries_apply_prime_pow hp (hq j) (ht j (Finset.mem_insert_self j t)) (g j) (hg j)]

/-- Values of the Euler product at powers of the prime `q v` are the coefficients of `g v`. -/
lemma eulerProduct_apply_prime_pow {ι : Type*} (q : ι → ℕ) (hN : Northcott q)
    (g : ι → PowerSeries ℤ) (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hg : ∀ i, PowerSeries.constantCoeff (g i) = 1) (v : ι) (k : ℕ) :
    ArithmeticFunction.eulerProduct (fun i ↦ ArithmeticFunction.ofPowerSeries (q i) (g i))
      (q v ^ k) = PowerSeries.coeff k (g v) := by
  classical
  have := hN
  have h1 := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q g hg (q v ^ k)
  have h2 : ∀ᶠ s : Finset ι in Filter.atTop, v ∈ s :=
    (Filter.eventually_ge_atTop ({v} : Finset ι)).mono
      fun s hs => Finset.singleton_subset_iff.mp hs
  obtain ⟨s, hs, hv⟩ := (h1.and h2).exists
  rw [← hs,
    ← Finset.mul_prod_erase s (fun i => ArithmeticFunction.ofPowerSeries (q i) (g i)) hv,
    mul_prod_apply_prime_pow (hq v) q g hq hg (s.erase v)
      (fun i hi h => (Finset.ne_of_mem_erase hi) (hinj h)) k,
    ArithmeticFunction.ofPowerSeries_apply_pow (hq v).one_lt]

lemma isMultiplicative_euler {ι : Type*} (q : ι → ℕ) (g : ι → PowerSeries ℤ)
    (hq : ∀ i, (q i).Prime) (hg : ∀ i, PowerSeries.constantCoeff (g i) = 1) :
    ArithmeticFunction.IsMultiplicative
      (ArithmeticFunction.eulerProduct (fun i ↦ ArithmeticFunction.ofPowerSeries (q i) (g i))) :=
  ArithmeticFunction.isMultiplicative_eulerProduct _ fun i =>
    ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow (q i) (hq i).isPrimePow (g i)
      (hg i)

/-- Coefficients of the inverse of a polynomial of degree at most two with constant term one. -/
lemma coeff_rec (S : PowerSeries ℤ) (α β : ℤ)
    (h : S * (1 + PowerSeries.C α * PowerSeries.X + PowerSeries.C β * PowerSeries.X ^ 2) = 1) :
    PowerSeries.coeff 0 S = 1 ∧ PowerSeries.coeff 1 S = -α ∧
      ∀ k, PowerSeries.coeff (k + 2) S =
        -α * PowerSeries.coeff (k + 1) S - β * PowerSeries.coeff k S := by
  have h' : S + PowerSeries.C α * (S * PowerSeries.X ^ 1) +
      PowerSeries.C β * (S * PowerSeries.X ^ 2) = 1 := by
    linear_combination h
  have key : ∀ n : ℕ, PowerSeries.coeff n S +
      α * (if 1 ≤ n then PowerSeries.coeff (n - 1) S else 0) +
      β * (if 2 ≤ n then PowerSeries.coeff (n - 2) S else 0) = if n = 0 then 1 else 0 := by
    intro n
    have h2 := congrArg (PowerSeries.coeff n) h'
    simpa only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_one] using h2
  have k0' : PowerSeries.constantCoeff S = 1 := by
    simpa using key 0
  have k0 : PowerSeries.coeff 0 S = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact k0'
  refine ⟨k0, ?_, fun k => ?_⟩
  · have h1 := key 1
    simp [k0'] at h1
    linarith
  · have hk := key (k + 2)
    simp [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega,
      show k + 2 - 1 = k + 1 by omega] at hk
    linarith

/-- A multiplicative function whose values at powers of `p` satisfy a two-term recurrence
satisfies the corresponding Hecke-type relation at `p`. -/
lemma rec_of_mult (a : ArithmeticFunction ℤ) (ha : a.IsMultiplicative) {p : ℕ} (hp : p.Prime)
    (c : ℕ → ℤ) (hc : ∀ k, a (p ^ k) = c k) (α β : ℤ) (h0 : c 0 = 1) (h1 : c 1 = -α)
    (hk : ∀ k, c (k + 2) = -α * c (k + 1) - β * c k) (m : ℕ) :
    a (p * m) = -α * a m - β * (if p ∣ m then a (m / p) else 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨e, m', hndvd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hcop : ∀ j, Nat.Coprime (p ^ j) m' := fun j =>
    Nat.Coprime.pow_left j (hp.coprime_iff_not_dvd.mpr hndvd)
  have e1 : p * (p ^ e * m') = p ^ (e + 1) * m' := by ring
  have L : a (p * (p ^ e * m')) = c (e + 1) * a m' := by
    rw [e1, ha.2 (hcop (e + 1)), hc]
  have M : a (p ^ e * m') = c e * a m' := by
    rw [ha.2 (hcop e), hc]
  rw [L, M]
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    have hnd : ¬ p ∣ p ^ 0 * m' := by
      rw [pow_zero, one_mul]
      exact hndvd
    have h1' : c (0 + 1) = -α := h1
    rw [if_neg hnd, h1', h0]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    have hd : p ∣ p ^ (j + 1) * m' := Dvd.intro (p ^ j * m') (by ring)
    have hdiv : p ^ (j + 1) * m' / p = p ^ j * m' := by
      rw [pow_succ', mul_assoc]
      exact Nat.mul_div_cancel_left _ hp.pos
    have N : a (p ^ j * m') = c j * a m' := by
      rw [ha.2 (hcop j), hc]
    have hk' : c (j + 1 + 1) = -α * c (j + 1) - β * c j := hk j
    rw [if_pos hd, hdiv, N, hk']
    ring

/-- The abstract statement: an Euler product over an index set in bijection-like position with
primes, whose local factors are inverses of polynomials of degree at most two. -/
theorem abstract_rec {ι : Type*} (q : ι → ℕ) (hN : Northcott q) (g : ι → PowerSeries ℤ)
    (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hshape : ∀ i, ∃ α β : ℤ,
      g i * (1 + PowerSeries.C α * PowerSeries.X + PowerSeries.C β * PowerSeries.X ^ 2) = 1)
    (v : ι) :
    ∃ A C : ℤ, ∀ m : ℕ,
      ArithmeticFunction.eulerProduct (fun i ↦ ArithmeticFunction.ofPowerSeries (q i) (g i))
          (q v * m) =
        A * ArithmeticFunction.eulerProduct
            (fun i ↦ ArithmeticFunction.ofPowerSeries (q i) (g i)) m -
          C * (if q v ∣ m then
            ArithmeticFunction.eulerProduct
              (fun i ↦ ArithmeticFunction.ofPowerSeries (q i) (g i)) (m / q v) else 0) := by
  have hg : ∀ i, PowerSeries.constantCoeff (g i) = 1 := by
    intro i
    obtain ⟨α, β, h⟩ := hshape i
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (coeff_rec (g i) α β h).1
  obtain ⟨α, β, h⟩ := hshape v
  obtain ⟨h0, h1, hk⟩ := coeff_rec (g v) α β h
  exact ⟨-α, β, fun m => rec_of_mult _ (isMultiplicative_euler q g hq hg) (hq v)
    (fun k => PowerSeries.coeff k (g v))
    (fun k => eulerProduct_apply_prime_pow q hN g hq hinj hg v k) α β h0 h1 hk m⟩

lemma shape_aux (P1 P2 P3 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] (a b : ℤ) :
    ∃ α β : ℤ,
      (if P1 then 1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
        else if P2 then 1 - Polynomial.X
        else if P3 then 1 + Polynomial.X
        else (1 : Polynomial ℤ)) =
      1 + Polynomial.C α * Polynomial.X + Polynomial.C β * Polynomial.X ^ 2 := by
  by_cases h1 : P1
  · exact ⟨-a, b, by rw [if_pos h1, Polynomial.C_neg]; ring⟩
  by_cases h2 : P2
  · exact ⟨-1, 0, by
      rw [if_neg h1, if_pos h2, Polynomial.C_neg, Polynomial.C_1, Polynomial.C_0]; ring⟩
  by_cases h3 : P3
  · exact ⟨1, 0, by
      rw [if_neg h1, if_neg h2, if_pos h3, Polynomial.C_1, Polynomial.C_0]; ring⟩
  · exact ⟨0, 0, by rw [if_neg h1, if_neg h2, if_neg h3, Polynomial.C_0]; ring⟩

lemma shape_good (a b : ℤ) :
    ∃ α β : ℤ, (1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 :
        Polynomial ℤ) =
      1 + Polynomial.C α * Polynomial.X + Polynomial.C β * Polynomial.X ^ 2 :=
  ⟨-a, b, by rw [Polynomial.C_neg]; ring⟩

lemma localPolynomial_shape (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    ∃ α β : ℤ, W.localPolynomial R =
      1 + Polynomial.C α * Polynomial.X + Polynomial.C β * Polynomial.X ^ 2 := by
  unfold WeierstrassCurve.localPolynomial
  classical
  exact shape_aux _ _ _ _ _

lemma localPowerSeries_shape (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    ∃ α β : ℤ, W.localPowerSeries R *
      (1 + PowerSeries.C α * PowerSeries.X + PowerSeries.C β * PowerSeries.X ^ 2) = 1 := by
  obtain ⟨α, β, h⟩ := localPolynomial_shape R W
  refine ⟨α, β, ?_⟩
  have h1 : ((W.localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) =
      1 + PowerSeries.C α * PowerSeries.X + PowerSeries.C β * PowerSeries.X ^ 2 := by
    rw [h]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_pow]
  rw [← h1]
  exact PowerSeries.invOfUnit_mul _ 1 (by rw [h1]; simp)

/-- The residue field of the completion of `ℚ` at `v` has `p` elements, `p` the prime of `v`. -/
lemma card_residueField
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  have h := Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv
  rw [h, Nat.card_zmod]

/-- Euler coefficient recurrence at every prime for the L-function of a Weierstrass curve over
`ℚ` (no ellipticity needed). -/
theorem euler_recurrence (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    ∃ A C : ℤ, ∀ m : ℕ, E.LFunction (p * m) =
      A * E.LFunction m - C * (if p ∣ m then E.LFunction (m / p) else 0) := by
  have hq : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))).Prime := by
    intro v
    rw [card_residueField v]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2
  have hinj : Function.Injective
      (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
    intro v w h
    have h' : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
        Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := h
    rw [card_residueField v, card_residueField w] at h'
    exact (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).injective (Subtype.ext h')
  have hN : Northcott
      (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) :=
    ⟨fun b => (Set.finite_Iic b).preimage hinj.injOn⟩
  have hv : Nat.card (IsLocalRing.ResidueField
      (((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
        ⟨p, hp⟩).adicCompletionIntegers ℚ)) = p := by
    have h := card_residueField
      ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩)
    exact h.trans (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
  have key := abstract_rec
    (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) hN
    (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
      (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ))
    hq hinj
    (fun v => localPowerSeries_shape (v.adicCompletionIntegers ℚ)
      (E.baseChange (v.adicCompletion ℚ)))
    ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩)
  simp only [hv] at key
  exact key

end BSDStep1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro E _ p hp
  obtain ⟨A, C, h⟩ := BSDStep1.euler_recurrence E p hp
  refine ⟨(A : ℂ), (C : ℂ), fun m => ?_⟩
  have h2 := congrArg (Int.cast : ℤ → ℂ) (h m)
  by_cases hd : p ∣ m
  · simpa [hd] using h2
  · simpa [hd] using h2

#print axioms OMA.solution

namespace BSDStep1

lemma constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  obtain ⟨α, β, h⟩ := localPowerSeries_shape R W
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact (coeff_rec _ α β h).1

lemma isMultiplicative_localEulerFactor (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : ArithmeticFunction.IsMultiplicative (W.localEulerFactor R) := by
  have hc := constantCoeff_localPowerSeries R W
  by_cases hfin : Finite (IsLocalRing.ResidueField R)
  · have := hfin
    haveI := Fintype.ofFinite (IsLocalRing.ResidueField R)
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.isPrimePow_card_of_field
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _ hc
  · have : Infinite (IsLocalRing.ResidueField R) := not_finite_iff_infinite.mp hfin
    have h0 : Nat.card (IsLocalRing.ResidueField R) = 0 := Nat.card_eq_zero_of_infinite
    have h1 : W.localEulerFactor R = 1 := by
      unfold WeierstrassCurve.localEulerFactor
      rw [h0]
      ext n
      simp [ArithmeticFunction.ofPowerSeries, hc]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The L-function coefficients of a Weierstrass curve over a number field are multiplicative. -/
theorem isMultiplicative_LFunction {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) : ArithmeticFunction.IsMultiplicative W.LFunction := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _
    fun p => isMultiplicative_localEulerFactor _ _

/-- The first L-function coefficient is one. -/
theorem LFunction_one {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 :=
  (isMultiplicative_LFunction W).1

theorem LFunction_one_rat (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    E.LFunction 1 = 1 :=
  LFunction_one E

end BSDStep1

#print axioms BSDStep1.LFunction_one
#print axioms BSDStep1.LFunction_one_rat
