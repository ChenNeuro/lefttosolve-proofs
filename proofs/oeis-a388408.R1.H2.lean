import OMAReductions.R_oeis_a388408_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a388408_R1.H2 := by
  show _root_.OMA.S_oeis_a388408.IsTerm 2 ∧ _root_.OMA.S_oeis_a388408.IsTermMinus 2
  refine ⟨?_, ?_⟩
  · show Nat.Prime (128 * 3 ^ 2 + 1)
    norm_num
  · show Nat.Prime (128 * 3 ^ 2 - 1)
    norm_num
