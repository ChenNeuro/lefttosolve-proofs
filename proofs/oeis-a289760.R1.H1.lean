import OMAReductions.R_oeis_a289760_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a289760_R1.H1 := by
  show 13 ∈ {p : ℕ | p.Prime ∧ OMA.S_oeis_a289760.HasMissingResidue p}
  simp only [Set.mem_setOf_eq]
  constructor
  · norm_num
  · refine ⟨5, ?_⟩
    intro hex
    obtain ⟨a, b, c, d, heq⟩ := hex
    have key : ∀ x : ZMod 13, x ^ 6 = 0 ∨ x ^ 6 = 1 ∨ x ^ 6 = 12 := by decide
    have ha := key a
    have hb := key b
    have hc := key c
    have hd := key d
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      rcases hc with hc | hc | hc <;> rcases hd with hd | hd | hd <;>
      rw [ha, hb, hc, hd] at heq <;>
      exact absurd heq (by decide)
