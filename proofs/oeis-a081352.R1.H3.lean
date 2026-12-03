import OMAReductions.R_oeis_a081352_R1
import Mathlib

private lemma negOne_pow_even {k : ℕ} (hk : ∃ r, k = r + r) : (-1 : ℤ) ^ k = 1 := by
  obtain ⟨r, hr⟩ := hk
  rw [hr, ← two_mul, pow_mul]
  have h2 : ((-1 : ℤ) ^ 2) = 1 := by norm_num
  rw [h2, one_pow]

private lemma negOne_pow_odd {k : ℕ} (hk : ∃ r, k = r + r + 1) : (-1 : ℤ) ^ k = -1 := by
  obtain ⟨r, hr⟩ := hk
  rw [hr, pow_succ]
  have h : (-1 : ℤ) ^ (r + r) = 1 := negOne_pow_even ⟨r, rfl⟩
  rw [h, one_mul]

private lemma threshold_eq (m : ℕ) :
    OMA.S_oeis_a081352.threshold (m + 3) =
      if (m + 3) % 2 = 0 then (m + 1) * (m + 2) + 1 else (m + 3) * m + 1 := by
  have h1 : (m + 3) - 2 = m + 1 := by omega
  have h2 : (m + 3) - 1 = m + 2 := by omega
  have h3 : (m + 3) - 3 = m := by omega
  simp only [OMA.S_oeis_a081352.threshold]
  rw [h1, h2, h3]

theorem OMA.solution : OMA.R_oeis_a081352_R1.H3 := by
  intro n hn
  have hex : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨m, hm⟩ := hex
  subst hm
  have hs : (m + 3) - 3 = m := by omega
  simp only [hs, threshold_eq]
  by_cases hpar : (m + 3) % 2 = 0
  · have hm2 : m % 2 = 1 := by omega
    have hsg : (-1 : ℤ) ^ m = -1 := negOne_pow_odd ⟨(m - 1) / 2, by omega⟩
    rw [if_pos hpar, hsg]
    push_cast
    ring
  · have hm2 : m % 2 = 0 := by omega
    have hsg : (-1 : ℤ) ^ m = 1 := negOne_pow_even ⟨m / 2, by omega⟩
    rw [if_neg hpar, hsg]
    push_cast
    ring
