import OMAReductions.R_oeis_a068704_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a068704_R1.H1 := by
  intro n hn1 hn2
  interval_cases n
  · refine ⟨1, by norm_num, ?_⟩
    rw [show OMA.S_oeis_a068704.powerConcat 1 1 = 11 by
      first | decide +kernel | rfl | norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]]
    norm_num
  · refine ⟨2, by norm_num, ?_⟩
    rw [show OMA.S_oeis_a068704.powerConcat 2 2 = 421 by
      first | decide +kernel | rfl | norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]]
    norm_num
  · refine ⟨1, by norm_num, ?_⟩
    rw [show OMA.S_oeis_a068704.powerConcat 3 1 = 31 by
      first | decide +kernel | rfl | norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]]
    norm_num
  · refine ⟨1, by norm_num, ?_⟩
    rw [show OMA.S_oeis_a068704.powerConcat 4 1 = 41 by
      first | decide +kernel | rfl | norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]]
    norm_num
  · refine ⟨2, by norm_num, ?_⟩
    rw [show OMA.S_oeis_a068704.powerConcat 5 2 = 2551 by
      first | decide +kernel | rfl | norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]]
    norm_num
  · refine ⟨1, by norm_num, ?_⟩
    rw [show OMA.S_oeis_a068704.powerConcat 6 1 = 61 by
      first | decide +kernel | rfl | norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]]
    norm_num
  · refine ⟨1, by norm_num, ?_⟩
    rw [show OMA.S_oeis_a068704.powerConcat 7 1 = 71 by
      first | decide +kernel | rfl | norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]]
    norm_num
  · refine ⟨2, by norm_num, ?_⟩
    rw [show OMA.S_oeis_a068704.powerConcat 8 2 = 6481 by
      first | decide +kernel | rfl | norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]]
    norm_num
  · refine ⟨2, by norm_num, ?_⟩
    rw [show OMA.S_oeis_a068704.powerConcat 9 2 = 8191 by
      first | decide +kernel | rfl | norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]]
    norm_num
  · refine ⟨1, by norm_num, ?_⟩
    rw [show OMA.S_oeis_a068704.powerConcat 10 1 = 101 by
      first | decide +kernel | rfl | norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]]
    norm_num
