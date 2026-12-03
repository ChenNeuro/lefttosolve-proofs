import OMAReductions.R_oeis_a092951_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a092951_R1.H2 := by
  intro s hs
  obtain ⟨p, hp, hpp⟩ := hs
  have h2p : 2 ≤ p := by
    first
    | exact Nat.Prime.two_le hpp
    | exact hpp.two_le
    | exact Nat.Prime.one_lt hpp
  have hm : p ∈ (s.filter Nat.Prime) := by
    first
    | exact Finset.mem_filter.mpr ⟨hp, hpp⟩
    | exact Finset.mem_filter.2 ⟨hp, hpp⟩
    | simp only [Finset.mem_filter]; exact ⟨hp, hpp⟩
  have hsup : p ≤ (s.filter Nat.Prime).sup id := by
    first
    | exact Finset.le_sup hm
    | exact Finset.le_sup (f := id) hm
    | exact Finset.le_sup (s := s.filter Nat.Prime) hm
  first
  | omega
  | intro h; omega
