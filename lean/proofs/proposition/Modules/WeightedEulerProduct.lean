import Mathlib

open Finset
open scoped BigOperators

namespace ReciprocalSupernorm

private theorem one_add_sum_le_product {ι : Type*} (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    (s : Finset ι) :
    1 + (∑ i ∈ s, g i) ≤ ∏ i ∈ s, (1 + g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    calc
      _ ≤ (1 + g a) * (1 + ∑ i ∈ s, g i) := by
        have h : 0 ≤ g a * (∑ i ∈ s, g i) :=
          mul_nonneg (hg a) (sum_nonneg fun i _ => hg i)
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity [hg a])

/-- A convergent weighted sum of factor magnitudes bounds the absolute
weighted expansion over all finite subsets. -/
theorem summable_weighted_finset_products {ι : Type*} (g f : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hf : ∀ i, 0 ≤ f i)
    (hs : Summable (fun i => (1 + g i) * f i)) :
    Summable (fun s : Finset ι => (1 + ∑ i ∈ s, g i) * ∏ i ∈ s, f i) := by
  have hm := summable_finsetProd_of_summable_nonneg (fun i => mul_nonneg (by positivity [hg i]) (hf i)) hs
  refine hm.of_nonneg_of_le (fun s => mul_nonneg
    (add_nonneg zero_le_one (sum_nonneg fun i _ => hg i))
    (prod_nonneg fun i _ => hf i)) ?_
  intro s
  rw [prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (one_add_sum_le_product g hg s) (prod_nonneg fun i _ => hf i)


end ReciprocalSupernorm
