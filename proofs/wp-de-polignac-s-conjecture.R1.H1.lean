import OMAReductions.R_wp_de_polignac_s_conjecture_R1
import Mathlib

theorem OMA.solution : OMA.R_wp_de_polignac_s_conjecture_R1.H1 := by
  intro h
  intro n hn0 hn_even
  obtain ⟨k, hk⟩ := hn_even
  have hk_eq : n = 2 * k := by omega
  have hk1 : 1 ≤ k := by omega
  have key : ∀ b : ℕ,
      ∃ a ∈ {p : ℕ | p.Prime ∧ (p + n).Prime ∧ ∀ q : ℕ, p < q → q < p + n → ¬ q.Prime}, b < a := by
    intro b
    obtain ⟨p, hMp, hodd, hp, hpk, hno⟩ := h k hk1 (b + 1)
    refine ⟨p, ?_, by omega⟩
    simp only [Set.mem_setOf_eq]
    have hp2 : 2 ≤ p := hp.two_le
    have hp3 : 3 ≤ p := by omega
    refine ⟨hp, ?_, ?_⟩
    · rw [hk_eq]
      exact hpk
    · intro q hq1 hq2 hqprime
      have hj : q = p + (q - p) := by omega
      have hj1 : 1 ≤ q - p := by omega
      have hj2 : q - p < 2 * k := by omega
      by_cases heven : (q - p) % 2 = 0
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, q - p = 2 * m := ⟨(q - p) / 2, by omega⟩
        have hm1 : 1 ≤ m := by omega
        have hm2 : m < k := by omega
        have hqeq : q = p + 2 * m := by omega
        have hno' : ¬ (p + 2 * m).Prime := hno m hm1 hm2
        rw [← hqeq] at hno'
        exact hno' hqprime
      · have hoddj : (q - p) % 2 = 1 := by omega
        have hqeven : q % 2 = 0 := by omega
        rcases hqprime.eq_two_or_odd with h | h
        · omega
        · omega
  first
  | exact Set.infinite_of_forall_exists_gt key
  | exact fun hfin =>
      let ⟨b, hb⟩ := hfin.bddAbove
      let ⟨a, ha, hgt⟩ := key b
      absurd hgt (not_lt_of_ge (hb ha))
