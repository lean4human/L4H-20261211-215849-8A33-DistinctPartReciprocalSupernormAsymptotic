import Mathlib

open Filter
open scoped Topology

namespace ReciprocalSupernorm

noncomputable def logSquareTerm (n : ℕ) : ℝ := ((n : ℝ) * (Real.log n) ^ 2)⁻¹

theorem summable_log_square : Summable logSquareTerm := by
  apply (summable_condensed_iff_of_eventually_nonneg
      (Filter.Eventually.of_forall (fun n => by unfold logSquareTerm; positivity)) ?_).mp
  · have hpow : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by decide)
    apply (hpow.mul_left ((Real.log 2) ^ 2)⁻¹).congr
    intro n
    have ht : (2 : ℝ) ^ n ≠ 0 := by positivity
    unfold logSquareTerm
    push_cast
    rw [Real.log_pow, mul_pow, mul_inv, mul_inv]
    symm
    calc
      _ = (2 : ℝ) ^ n * (((2 : ℝ) ^ n)⁻¹ * (((n : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹)) := by
        ac_rfl
      _ = _ := by
        rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
        ac_rfl
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn'
    have hcast : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hlog_le := Real.log_le_log (zero_lt_one.trans hn') hcast
    apply inv_anti₀ (by positivity)
    exact mul_le_mul hcast (pow_le_pow_left₀ hlog.le hlog_le 2) (sq_nonneg _) (by positivity)


end ReciprocalSupernorm
