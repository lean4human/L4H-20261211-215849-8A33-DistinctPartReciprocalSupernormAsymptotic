import GroupWeightedCoefficients
import WeightedEulerProduct

open PowerSeries Finset Set
open scoped BigOperators PowerSeries.WithPiTopology

namespace ReciprocalSupernorm

private def subsetDegree (s : Finset ℕ) := ∑ i ∈ s, 2 * (i + 1)
private def subsetWeight (u : ℕ → ℝ) (s : Finset ℕ) := ∏ i ∈ s, u i
private noncomputable def kernelMonomial (u : ℕ → ℝ) (i : ℕ) : ℝ⟦X⟧ :=
  C (u i) * (X : ℝ⟦X⟧) ^ (2 * (i + 1))

noncomputable def kernelSeries (u : ℕ → ℝ) : ℝ⟦X⟧ := ∏' i, (1 + kernelMonomial u i)

private theorem coeff_kernel_subset (u : ℕ → ℝ) (n : ℕ) (s : Finset ℕ) :
    coeff n (∏ i ∈ s, kernelMonomial u i) =
      if subsetDegree s = n then subsetWeight u s else 0 := by
  simp only [kernelMonomial, prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, coeff_C_mul_X_pow,
    subsetDegree, subsetWeight]
  by_cases h : n = ∑ i ∈ s, 2 * (i + 1) <;> simp [h, eq_comm]

/-- A signed formal product has an absolutely summable first moment whenever
the weighted sum of its individual factor coefficients converges. Its total
coefficient sum is the corresponding real Euler product. -/
theorem kernel_series_first_moment (u : ℕ → ℝ)
    (hu : Summable (fun i : ℕ => (((2 * (i + 1) : ℕ) : ℝ) + 1) * |u i|)) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * |(kernelSeries u).coeff n|) ∧
    HasSum (fun n => coeff n (kernelSeries u)) (∏' i, (1 + u i)) := by
  have hweighted : Summable (fun s : Finset ℕ => ((subsetDegree s : ℝ) + 1) * |subsetWeight u s|) := by
    simpa only [subsetDegree, subsetWeight, Finset.abs_prod, Nat.cast_sum, add_comm] using
      summable_weighted_finset_products (fun i : ℕ => ((2 * (i + 1) : ℕ) : ℝ))
        (fun i => |u i|) (fun _ => Nat.cast_nonneg _) (fun _ => abs_nonneg _) (by simpa [add_comm] using hu)
  have hAbs : Summable (fun s => |subsetWeight u s|) := by
    apply hweighted.of_nonneg_of_le (fun s => abs_nonneg _) (fun s => ?_)
    nlinarith [mul_nonneg (Nat.cast_nonneg (subsetDegree s) : 0 ≤ (subsetDegree s : ℝ))
      (abs_nonneg (subsetWeight u s))]
  have hW : Summable (subsetWeight u) := hAbs.of_norm_bounded (fun s => by rw [Real.norm_eq_abs])
  have hPS : Summable (fun s : Finset ℕ => ∏ i ∈ s, kernelMonomial u i) := by
    apply (WithPiTopology.summable_iff_summable_coeff _).mpr
    intro n
    refine hAbs.of_norm_bounded (fun s => ?_)
    rw [coeff_kernel_subset, Real.norm_eq_abs]
    split <;> simp
  have hcoeff (n : ℕ) : (kernelSeries u).coeff n = groupedCoefficients subsetDegree (subsetWeight u) n := by
    unfold kernelSeries groupedCoefficients
    rw [tprod_one_add hPS, hPS.map_tsum _ (WithPiTopology.continuous_coeff _ _), _root_.tsum_subtype]
    apply tsum_congr
    intro s
    rw [coeff_kernel_subset]
    by_cases h : subsetDegree s = n <;> simp [h]
  simp only [hcoeff]
  rw [tprod_one_add hW]
  exact grouped_coefficients_first_moment subsetDegree (subsetWeight u) hweighted


end ReciprocalSupernorm
