import Mathlib

open Set
open scoped BigOperators

namespace ReciprocalSupernorm

noncomputable def groupedCoefficients {ι : Type*} (degree : ι → ℕ) (w : ι → ℝ) (n : ℕ) : ℝ :=
  ∑' a : degree ⁻¹' {n}, w a

/-- Grouping a weighted absolutely summable family by its degrees preserves its
sum and keeps an absolutely summable first moment. -/
theorem grouped_coefficients_first_moment {ι : Type*} (degree : ι → ℕ) (w : ι → ℝ)
    (h : Summable (fun a => ((degree a : ℝ) + 1) * |w a|)) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * |groupedCoefficients degree w n|) ∧
    HasSum (groupedCoefficients degree w) (∑' a, w a) := by
  have hAbs : Summable (fun a => |w a|) := by
    refine h.of_nonneg_of_le (fun a => abs_nonneg _) (fun a => ?_)
    nlinarith [mul_nonneg (Nat.cast_nonneg (degree a) : 0 ≤ (degree a : ℝ)) (abs_nonneg (w a))]
  have hw : Summable w := by
    exact hAbs.of_norm_bounded (fun a => by rw [Real.norm_eq_abs])
  have hgroup := h.hasSum.tsum_fiberwise degree
  refine ⟨hgroup.summable.of_nonneg_of_le (fun n => by positivity) ?_, hw.hasSum.tsum_fiberwise degree⟩
  intro n
  have hfiber : Summable (fun a : degree ⁻¹' {n} => |w a|) := hAbs.subtype _
  have habs : |groupedCoefficients degree w n| ≤ ∑' a : degree ⁻¹' {n}, |w a| := by
    simpa only [groupedCoefficients, ← Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hfiber)
  have hEq : (∑' a : degree ⁻¹' {n}, ((degree a : ℝ) + 1) * |w a|) =
      ((n : ℝ) + 1) * (∑' a : degree ⁻¹' {n}, |w a|) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro a
    have ha : degree a = n := a.property
    rw [ha]
  rw [hEq]
  exact mul_le_mul_of_nonneg_left habs (by positivity)


end ReciprocalSupernorm
