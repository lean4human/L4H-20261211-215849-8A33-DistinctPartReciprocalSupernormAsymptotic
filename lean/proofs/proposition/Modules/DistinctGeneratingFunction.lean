import CorrectionKernel
import SummableFirstMoment

open PowerSeries
open scoped BigOperators PowerSeries.WithPiTopology

namespace ReciprocalSupernorm

private def allCharacter (w : ℕ → ℝ) (j m : ℕ) := (w j) ^ m
private def distinctCharacter (w : ℕ → ℝ) (j m : ℕ) := if m = 1 then w j else 0
private def correctionCharacter (w : ℕ → ℝ) (j m : ℕ) := if m = 2 then -(w j)^2 else 0

private noncomputable def factor (f : ℕ → ℕ → ℝ) (i : ℕ) : ℝ⟦X⟧ :=
  1 + ∑' j : ℕ, f (i + 1) (j + 1) • (X : ℝ⟦X⟧) ^ ((i + 1) * (j + 1))

/-- The full and distinct partition series differ by the product over the
squares of the single-part monomials. This holds for arbitrary real weights. -/
theorem distinct_genFun (w : ℕ → ℝ) :
    Nat.Partition.genFun (allCharacter w) * Nat.Partition.genFun (correctionCharacter w) =
      Nat.Partition.genFun (distinctCharacter w) := by
  rw [Nat.Partition.genFun_eq_tprod, Nat.Partition.genFun_eq_tprod, Nat.Partition.genFun_eq_tprod]
  rw [← (Nat.Partition.multipliable_genFun (allCharacter w)).tprod_mul
    (Nat.Partition.multipliable_genFun (correctionCharacter w))]
  apply tprod_congr
  intro i
  change factor (allCharacter w) i * factor (correctionCharacter w) i = factor (distinctCharacter w) i
  let u : ℝ⟦X⟧ := C (w (i + 1)) * (X : ℝ⟦X⟧) ^ (i + 1)
  have hu : u.constantCoeff = 0 := by simp [u]
  have hpow (j : ℕ) :
      ((w (i + 1)) ^ j) • (X : ℝ⟦X⟧) ^ ((i + 1) * j) = u ^ j := by
    simp [PowerSeries.smul_eq_C_mul, u, mul_pow, ← pow_mul]
  have hall : factor (allCharacter w) i = ∑' j : ℕ, u ^ j := by
    unfold factor allCharacter
    simp_rw [hpow]
    simpa using (WithPiTopology.summable_pow_of_constantCoeff_eq_zero hu).sum_add_tsum_nat_add 1
  have hdistinct : factor (distinctCharacter w) i = 1 + u := by
    unfold factor
    congr 1
    rw [tsum_eq_single 0]
    · simp [distinctCharacter, u, PowerSeries.smul_eq_C_mul]
    · intro j hj
      simp [distinctCharacter, hj]
  have hcorrection : factor (correctionCharacter w) i = 1 - u ^ 2 := by
    unfold factor
    rw [tsum_eq_single 1]
    · simp only [correctionCharacter, Nat.reduceAdd, ite_eq_left, neg_smul, hpow, sub_eq_add_neg]
    · intro j hj
      have h : j + 1 ≠ 2 := by omega
      simp [correctionCharacter, h]
  rw [hall, hcorrection, hdistinct]
  calc
    _ = ((∑' j : ℕ, u ^ j) * (1 - u)) * (1 + u) := by ring
    _ = _ := by rw [WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hu, one_mul]

private theorem all_multiset_weight (w : ℕ → ℝ) (s : Multiset ℕ) :
    s.toFinsupp.prod (allCharacter w) = (s.map w).prod := by
  induction s using Quotient.inductionOn with
  | _ l =>
    simpa only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply,
      allCharacter, Multiset.quot_mk_to_coe, List.toFinset_coe, Multiset.coe_count,
      Multiset.map_coe, Multiset.prod_coe] using (Finset.prod_list_map_count l w).symm

private theorem distinct_multiset_weight (w : ℕ → ℝ) (s : Multiset ℕ) :
    s.toFinsupp.prod (distinctCharacter w) = if s.Nodup then (s.map w).prod else 0 := by
  classical
  by_cases hs : s.Nodup
  · rw [ite_eq_left hs, ← all_multiset_weight]
    simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
    apply Finset.prod_congr rfl
    intro i hi
    have hc : s.count i = 1 := le_antisymm (Multiset.nodup_iff_count_le_one.mp hs i)
      (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hi))
    simp [allCharacter, distinctCharacter, hc]
  · rw [ite_eq_right hs]
    simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
    have hex : ∃ i : ℕ, 1 < s.count i := by
      by_contra! hall
      exact hs (Multiset.nodup_iff_count_le_one.mpr hall)
    obtain ⟨i, hi⟩ := hex
    have him : i ∈ s.toFinset := Multiset.mem_toFinset.mpr
      (Multiset.count_pos.mp (zero_lt_one.trans hi))
    exact Finset.prod_eq_zero him (by simp [distinctCharacter, hi.ne'])

theorem coeff_all_multiset (w : ℕ → ℝ) (n : ℕ) :
    (Nat.Partition.genFun (allCharacter w)).coeff n = ∑ p : Nat.Partition n, (p.parts.map w).prod := by
  simp only [Nat.Partition.coeff_genFun, all_multiset_weight]

theorem coeff_distinct_multiset (w : ℕ → ℝ) (n : ℕ) :
    (Nat.Partition.genFun (distinctCharacter w)).coeff n =
      ∑ p : Nat.Partition n, if p.parts.Nodup then (p.parts.map w).prod else 0 := by
  simp only [Nat.Partition.coeff_genFun, distinct_multiset_weight]

private theorem correction_eq_kernel (w : ℕ → ℝ) :
    Nat.Partition.genFun (correctionCharacter w) = kernelSeries (fun i => -(w (i + 1)) ^ 2) := by
  rw [Nat.Partition.genFun_eq_tprod]
  unfold kernelSeries
  apply tprod_congr
  intro i
  congr 1
  rw [tsum_eq_single 1]
  · change (correctionCharacter w (i + 1) (1 + 1)) • X ^ ((i + 1) * (1 + 1)) =
      C (-(w (i + 1)) ^ 2) * X ^ (2 * (i + 1))
    simp [correctionCharacter, PowerSeries.smul_eq_C_mul, mul_comm (i + 1)]
  · intro j hj
    have h : j + 1 ≠ 2 := by omega
    simp [correctionCharacter, h]

theorem distinct_convolution (w : ℕ → ℝ) (n : ℕ) :
    (∑ p : Nat.Partition n, if p.parts.Nodup then (p.parts.map w).prod else 0) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ p : Nat.Partition (n - k), (p.parts.map w).prod) *
          coeff k (kernelSeries (fun i => -(w (i + 1)) ^ 2)) := by
  rw [← coeff_distinct_multiset, ← distinct_genFun, correction_eq_kernel, mul_comm,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [coeff_all_multiset, mul_comm]


end ReciprocalSupernorm
