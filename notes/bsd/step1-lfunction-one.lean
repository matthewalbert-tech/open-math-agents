import Mathlib

-- bsd-step1: standalone lemma, the first L-function coefficient of a Weierstrass curve over a
-- number field is 1 (and the coefficients are multiplicative). Scratch header: plain Mathlib,
-- since WeierstrassCurve.LFunction is defined in Mathlib. Checked with leancheck in this form.
-- To use inside a site file: replace the import line by the file's own import and drop the
-- two print lines at the end.

namespace BSDStep1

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

#print axioms BSDStep1.isMultiplicative_LFunction
#print axioms BSDStep1.LFunction_one
#print axioms BSDStep1.LFunction_one_rat
