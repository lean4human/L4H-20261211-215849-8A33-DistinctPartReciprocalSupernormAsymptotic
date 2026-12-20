-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import DistinctSupernormReduction
import D5.S3.Arith.Partitions.SupernormSizeAsymptotic

open Filter
open scoped Topology BigOperators

private theorem nthPrime_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      c * (((i + 1 : ℕ) : ℝ) * Real.log (i + 1 : ℕ)) ≤ (Nat.nth Nat.Prime i : ℝ) := by
  let p (i : ℕ) := Nat.nth Nat.Prime i
  have hmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpTop : Tendsto (fun i => (p i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  have h := D5.S3.Arith.Robin.PriceRecord.PrimeBoundarySecondOrder.pi_normalized.comp hpTop
  have hb := h.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [hb] with i hi
  have hcount : Nat.primeCounting (p i) = i + 1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime i
  change Real.log (p i : ℝ) *
    D5.S3.Arith.Robin.PriceRecord.QuantitativePrimeAbel.primeCount (p i : ℝ) /
      (p i : ℝ) < 2 at hi
  simp only [D5.S3.Arith.Robin.PriceRecord.QuantitativePrimeAbel.primeCount,
    Nat.floor_natCast, hcount] at hi
  have hp : (0 : ℝ) < p i := by exact_mod_cast (Nat.prime_nth_prime i).pos
  have hp0 : 1 ≤ p 0 := (Nat.prime_nth_prime 0).pos
  have hindex : i + 1 ≤ p i := by
    simpa using (Nat.add_le_add_left hp0 i).trans (hmono.add_le_nat i 0)
  have hlog := Real.log_le_log
    (show (0 : ℝ) < (i + 1 : ℕ) by positivity) (show ((i + 1 : ℕ) : ℝ) ≤ p i by exact_mod_cast hindex)
  have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ (i + 1 : ℕ) by positivity)
  have hbound := (div_lt_iff₀ hp).mp hi
  change 1 / 2 * (((i + 1 : ℕ) : ℝ) * Real.log (i + 1 : ℕ)) ≤ (p i : ℝ)
  nlinarith only [hmul, hbound]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  apply ReciprocalSupernorm.distinct_limit_of_full_limit ?_ nthPrime_lower
  simpa only [ReciprocalSupernorm.prime_weight_product, D5.S3.Arith.Partitions.SupernormSizeAsymptotic.Wsize,
    D5.S3.Arith.Partitions.SupernormSizeAsymptotic.supernorm] using
      D5.S3.Arith.Partitions.SupernormSizeAsymptotic.result
