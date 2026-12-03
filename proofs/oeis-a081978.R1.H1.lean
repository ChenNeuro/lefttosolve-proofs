import OMAReductions.R_oeis_a081978_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a081978_R1.H1 := by
  show ∀ j : ℕ, 1 < j → j ≤ 10 → ∃ m : ℕ, 0 < m ∧ (Nat.divisors (OMA.S_oeis_a081978.tri m)).card = 2 * j
  intro j hj1 hj2
  have hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, by norm_num, by decide +kernel⟩
  · exact ⟨7, by norm_num, by decide +kernel⟩
  · exact ⟨11, by norm_num, by decide +kernel⟩
  · exact ⟨31, by norm_num, by decide +kernel⟩
  · exact ⟨23, by norm_num, by decide +kernel⟩
  · exact ⟨127, by norm_num, by decide +kernel⟩
  · exact ⟨15, by norm_num, by decide +kernel⟩
  · exact ⟨24, by norm_num, by decide +kernel⟩
  · exact ⟨32, by norm_num, by decide +kernel⟩
