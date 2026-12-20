import Mathlib

open Filter Finset
open scoped Topology BigOperators

namespace ReciprocalSupernorm

/-- The signed correction product evaluated at one. -/
theorem prime_square_euler_factor :
    HasProd (fun p : Nat.Primes => 1 - ((p : ℕ) : ℝ)⁻¹ ^ 2) (6 / Real.pi ^ 2) := by
  have hz := riemannZeta_eulerProduct_hasProd (s := (2 : ℂ)) (by norm_num)
  have hne : riemannZeta (2 : ℂ) ≠ 0 := by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  have h := hz.inv₀ hne
  rw [riemannZeta_two] at h
  simp only [inv_inv] at h
  have hfactor (p : Nat.Primes) :
      1 - (p : ℂ) ^ (-(2 : ℂ)) = ((1 - ((p : ℕ) : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.cpow_neg]
    push_cast
    norm_num [inv_pow]
  simp only [hfactor] at h
  unfold HasProd at h ⊢
  have hr := (Complex.continuous_re.tendsto _).comp h
  convert hr using 1
  · funext s
    simp only [Function.comp_apply, ← Complex.ofReal_prod, Complex.ofReal_re]
  · have heq : (((Real.pi : ℂ) ^ 2 / 6)⁻¹) = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
      rw [inv_div]
      push_cast
      norm_num
    rw [heq, Complex.ofReal_re]


end ReciprocalSupernorm
