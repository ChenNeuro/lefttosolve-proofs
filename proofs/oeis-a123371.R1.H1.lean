import OMAReductions.R_oeis_a123371_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a123371_R1.H1 := by
  intro n hn1 hn2
  have h4 : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases h4 with rfl | rfl | rfl | rfl
  · refine ⟨3, by norm_num, ?_⟩
    rw [show 1 + ∑ i ∈ Finset.Icc 1 3, i ^ (2 * 1 - 1) = 7 by decide +kernel]
    norm_num
  · refine ⟨3, by norm_num, ?_⟩
    rw [show 1 + ∑ i ∈ Finset.Icc 1 3, i ^ (2 * 2 - 1) = 37 by decide +kernel]
    norm_num
  · refine ⟨3, by norm_num, ?_⟩
    rw [show 1 + ∑ i ∈ Finset.Icc 1 3, i ^ (2 * 3 - 1) = 277 by decide +kernel]
    norm_num
  · refine ⟨4, by norm_num, ?_⟩
    rw [show 1 + ∑ i ∈ Finset.Icc 1 4, i ^ (2 * 4 - 1) = 18701 by decide +kernel]
    norm_num
