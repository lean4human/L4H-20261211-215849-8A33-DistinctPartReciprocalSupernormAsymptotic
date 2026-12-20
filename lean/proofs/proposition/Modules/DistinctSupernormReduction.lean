import DistinctGeneratingFunction
import PrimeWeightTail
import SummableFirstMoment

open Filter Finset
open scoped Topology BigOperators

namespace ReciprocalSupernorm

theorem prime_weight_product (s : Multiset ℕ) :
    (s.map primeWeight).prod =
      1 / ((s.map (fun k => Nat.nth Nat.Prime (k - 1))).prod : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons k s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, ih, primeWeight, Nat.cast_mul, one_div, mul_inv]

private theorem bound_from_scaled_limit (a : ℕ → ℝ) {L : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop (𝓝 L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |a n| ≤ M / ((n : ℝ) + 1) := by
  obtain ⟨B, hB⟩ := h.cauchySeq.norm_bddAbove
  have hb (n : ℕ) : (n : ℝ) * |a n| ≤ B := by
    simpa only [Real.norm_eq_abs, abs_mul, Nat.abs_cast] using
      hB (Set.mem_range_self n)
  have hB0 : 0 ≤ B := by simpa using hb 0
  let M := max |a 0| (2 * B)
  refine ⟨M, (abs_nonneg _).trans (le_max_left _ _), ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp [M]
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ |a n| * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = 2 * ((n : ℝ) * |a n|) := by ring
    _ ≤ 2 * B := mul_le_mul_of_nonneg_left (hb n) (by norm_num)
    _ ≤ M := le_max_right _ _

/-- The reciprocal supernorm sum over partitions into distinct parts. -/
noncomputable def distinctSupernormSum (n : ℕ) : ℝ := by
  classical
  exact ∑ p : Nat.Partition n,
    if p.parts.Nodup then 1 / ((p.parts.map (fun k => Nat.nth Nat.Prime (k - 1))).prod : ℝ)
    else 0

/-- Transfers the unrestricted partition limit using a lower bound for the n-th prime. -/
theorem distinct_limit_of_full_limit
    (hAll : Tendsto (fun n : ℕ => (n : ℝ) *
      ∑ p : Nat.Partition n, (p.parts.map primeWeight).prod)
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)))
    (hPrimes : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      c * (((i + 1 : ℕ) : ℝ) * Real.log (i + 1 : ℕ)) ≤ (Nat.nth Nat.Prime i : ℝ)) :
    Tendsto (fun n : ℕ => (n : ℝ) * distinctSupernormSum n) atTop
      (𝓝 (6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2)) := by
  classical
  let a (n : ℕ) := ∑ p : Nat.Partition n, (p.parts.map primeWeight).prod
  let u (i : ℕ) := -(primeWeight (i + 1)) ^ 2
  let b (k : ℕ) := PowerSeries.coeff k (kernelSeries u)
  obtain ⟨M, hM, hbound⟩ := bound_from_scaled_limit a hAll
  obtain ⟨c, hc, hLower⟩ := hPrimes
  have hwt := summable_prime_weighted_squares hc hLower
  obtain ⟨hb, hbSum⟩ := kernel_series_first_moment u hwt
  have hbval : (∑' k, b k) = 6 / Real.pi ^ 2 := by
    rw [hbSum.tsum_eq]
    exact prime_square_product_nat.tprod_eq
  have hlim := convolution_first_moment a b hM hAll hbound hb
  rw [hbval, show Real.exp Real.eulerMascheroniConstant * (6 / Real.pi ^ 2) =
    6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 by ring] at hlim
  unfold distinctSupernormSum
  apply hlim.congr
  intro n
  congr 1
  rw [← distinct_convolution primeWeight n]
  simp only [prime_weight_product]

end ReciprocalSupernorm
