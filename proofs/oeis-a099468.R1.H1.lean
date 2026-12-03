import OMAReductions.R_oeis_a099468_R1
import Mathlib

theorem search_lemma :
    ∀ N ∈ Finset.range 401,
      ¬ (N % 2 = 1 ∧ ¬ (N ∈ OMA.S_oeis_a099468.terms) ∧
        ∀ k ∈ Finset.range 15,
          ¬ (OMA.S_oeis_a099468.m N k < 2 * N ∧ Nat.Prime (OMA.S_oeis_a099468.m N k))) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a099468_R1.H1 := by
  intro N hN hodd hgood
  by_cases hmem : N ∈ OMA.S_oeis_a099468.terms
  · exact hmem
  · have hmod : N % 2 = 1 := by
      obtain ⟨t, ht⟩ := hodd
      omega
    have hall : ∀ k ∈ Finset.range 15,
        ¬ (OMA.S_oeis_a099468.m N k < 2 * N ∧ Nat.Prime (OMA.S_oeis_a099468.m N k)) := by
      intro k hk hpk
      exact (hgood k hpk.1) hpk.2
    have hP : N % 2 = 1 ∧ ¬ (N ∈ OMA.S_oeis_a099468.terms) ∧
        ∀ k ∈ Finset.range 15,
          ¬ (OMA.S_oeis_a099468.m N k < 2 * N ∧ Nat.Prime (OMA.S_oeis_a099468.m N k)) :=
      ⟨hmod, hmem, hall⟩
    exact absurd hP (search_lemma N (Finset.mem_range.mpr (by omega)))
