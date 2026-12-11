import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let distinctSupernormSum (n : ℕ) : ℝ :=
    Finset.sum (Finset.univ : Finset (Nat.Partition n)) fun partition =>
      if partition.parts.Nodup then
        1 / ((partition.parts.map (fun part => Nat.nth Nat.Prime (part - 1))).prod : ℝ)
      else 0
  exact Filter.Tendsto
    (fun n : ℕ => (n : ℝ) * distinctSupernormSum n)
    Filter.atTop
    (nhds (6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2))
