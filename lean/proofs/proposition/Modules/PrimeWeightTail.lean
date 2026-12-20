import LogSquareSeries
import SupernormEulerFactor

open Filter
open scoped Topology

namespace ReciprocalSupernorm

noncomputable def primeWeight (k : ℕ) : ℝ := (Nat.nth Nat.Prime (k - 1) : ℝ)⁻¹

theorem prime_square_product_nat :
    HasProd (fun i : ℕ => 1 - primeWeight (i + 1) ^ 2) (6 / Real.pi ^ 2) := by
  let : Infinite (Set.ofPred Nat.Prime) := Nat.infinite_setOfPred_prime.to_subtype
  let e : ℕ ≃ Nat.Primes := (Nat.Subtype.orderIsoOfNat (Set.ofPred Nat.Prime)).toEquiv
  have h := (e.hasProd_iff).2 prime_square_euler_factor
  have heq : (fun n : ℕ => 1 - ((e n : ℕ) : ℝ)⁻¹ ^ 2) =
      (fun n : ℕ => 1 - primeWeight (n + 1) ^ 2) := by
    funext n
    have he : (e n : ℕ) = Nat.nth Nat.Prime n :=
      (Nat.nth_apply_eq_orderIsoOfNat Nat.infinite_setOfPred_prime n).symm
    simp [primeWeight, he]
  exact heq ▸ h

theorem summable_prime_weighted_squares {c : ℝ} (hc : 0 < c)
    (hLower : ∀ᶠ i : ℕ in atTop,
      c * (((i + 1 : ℕ) : ℝ) * Real.log (i + 1 : ℕ)) ≤ (Nat.nth Nat.Prime i : ℝ)) :
    Summable (fun i : ℕ => (((2 * (i + 1) : ℕ) : ℝ) + 1) * |-(primeWeight (i + 1)) ^ 2|) := by
  have hSum := (summable_log_square.comp_injective Nat.succ_injective).mul_left (3 / c ^ 2)
  apply hSum.of_norm_bounded_eventually_nat
  filter_upwards [hLower, eventually_ge_atTop (1 : ℕ)] with i hi hi1
  let k : ℝ := ((i + 1 : ℕ) : ℝ)
  let p : ℝ := Nat.nth Nat.Prime i
  have hk : 1 < k := by
    dsimp [k]
    exact_mod_cast (show 1 < i + 1 by omega)
  have hl : 0 < Real.log k := Real.log_pos hk
  have hg : 0 < c * (k * Real.log k) := by positivity
  have hp : 0 < p := hg.trans_le hi
  have hiSq : (c * (k * Real.log k)) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hg.le hi 2
  simp only [Real.norm_eq_abs, primeWeight, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat,
    logSquareTerm, Function.comp_apply, Nat.succ_eq_add_one]
  change abs ((2 * k + 1) * abs (-(p⁻¹) ^ 2)) ≤ (3 / c ^ 2) * (k * Real.log k ^ 2)⁻¹
  rw [abs_of_nonneg (by positivity), abs_neg, abs_of_nonneg (sq_nonneg _), inv_pow]
  calc
    _ ≤ (3 * k) * (p ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (3 * k) * ((c * (k * Real.log k)) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hiSq) (by positivity)
    _ = _ := by field_simp [hc.ne', (zero_lt_one.trans hk).ne', hl.ne']


end ReciprocalSupernorm
