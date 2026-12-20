import Mathlib

open Filter Finset
open scoped Topology BigOperators

namespace ReciprocalSupernorm

/-- A coefficient asymptotic of order `1/n` is stable under convolution
by a real kernel with absolutely summable first moment. -/
theorem convolution_first_moment (a b : ℕ → ℝ) {L M : ℝ} (hM : 0 ≤ M)
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop (𝓝 L))
    (hbound : ∀ n : ℕ, |a n| ≤ M / ((n : ℝ) + 1))
    (hb : Summable (fun k : ℕ => ((k : ℝ) + 1) * |b k|)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∑ k ∈ range (n + 1), a (n - k) * b k)
      atTop (𝓝 (L * ∑' k, b k)) := by
  have hdenom : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop := by
    have heq : (fun n : ℕ => (n : ℝ) + 1) = (fun n : ℕ => (n : ℝ)) ∘ (fun n => n + 1) := by
      funext n
      simp
    rw [heq]
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hinv : Tendsto (fun n : ℕ => (((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hdenom
  have hsup : Tendsto (fun n : ℕ => M / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul M
  have ha0 : Tendsto a atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hsup
    intro n
    simpa only [Real.norm_eq_abs] using hbound n
  let f (n k : ℕ) := if k ≤ n then (n : ℝ) * a (n - k) * b k else 0
  have hdom : Summable (fun k : ℕ => M * (((k : ℝ) + 1) * |b k|)) := hb.mul_left M
  have hfixed (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 (L * b k)) := by
    have hsub := tendsto_sub_atTop_nat k
    have hadd : Tendsto (fun n : ℕ =>
        ((n - k : ℕ) : ℝ) * a (n - k) + (k : ℝ) * a (n - k)) atTop (𝓝 L) := by
      simpa using (ha.comp hsub).add ((ha0.comp hsub).const_mul (k : ℝ))
    apply (hadd.mul_const (b k)).congr'
    filter_upwards [eventually_ge_atTop k] with n hkn
    simp only [f, ite_eq_left hkn, Nat.cast_sub hkn]
    ring
  have hterm (n k : ℕ) : ‖f n k‖ ≤ M * (((k : ℝ) + 1) * |b k|) := by
    by_cases hkn : k ≤ n
    · simp only [f, ite_eq_left hkn, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
      have hp : 0 < ((n - k : ℕ) : ℝ) + 1 := by positivity
      have hn : (n : ℝ) ≤ ((k : ℝ) + 1) * (((n - k : ℕ) : ℝ) + 1) := by
        rw [Nat.cast_sub hkn]
        have hsub : 0 ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (by exact_mod_cast hkn)
        nlinarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) hsub]
      have hna : (n : ℝ) * |a (n - k)| ≤ M * ((k : ℝ) + 1) := by
        calc
          _ ≤ (n : ℝ) * (M / (((n - k : ℕ) : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (hbound (n - k)) (Nat.cast_nonneg n)
          _ = M * ((n : ℝ) / (((n - k : ℕ) : ℝ) + 1)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).2 hn) hM
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hna (abs_nonneg (b k))
    · simp only [f, ite_eq_right hkn, norm_zero]
      positivity
  have ht := tendsto_tsum_of_dominated_convergence hdom hfixed
    (Filter.Eventually.of_forall hterm)
  rw [tsum_mul_left] at ht
  apply ht.congr'
  apply Filter.Eventually.of_forall
  intro n
  change (∑' k, f n k) = (n : ℝ) * ∑ k ∈ range (n + 1), a (n - k) * b k
  rw [tsum_eq_sum (s := range (n + 1))]
  · rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [f, ite_eq_left hkn]
    ring
  · intro k hk
    simp only [mem_range, not_lt] at hk
    exact ite_eq_right (by omega)


end ReciprocalSupernorm
