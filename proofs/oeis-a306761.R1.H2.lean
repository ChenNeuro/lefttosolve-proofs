import OMAReductions.R_oeis_a306761_R1
import Mathlib

lemma ofDigits_mod9 (l : List ℕ) : Nat.ofDigits 10 l % 9 = l.sum % 9 := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons d l ih =>
    simp [Nat.ofDigits, List.sum_cons]
    omega

lemma digits_sum_mod9 (n : ℕ) : (Nat.digits 10 n).sum % 9 = n % 9 := by
  have h := ofDigits_mod9 (Nat.digits 10 n)
  rw [Nat.ofDigits_digits] at h
  exact h.symm

theorem OMA.solution : OMA.R_oeis_a306761_R1.H2 := by
  intro n k hk heven
  have hkS : k.primeFactors.card = n ∧ ∀ p ∈ k.primeFactors,
      (Nat.digits 10 (k / p)).sum = (Nat.digits 10 k).sum := by
    simpa only [OMA.S_oeis_a306761.S, Set.mem_setOf_eq] using hk
  obtain ⟨_, hdig⟩ := hkS
  by_cases h0 : k = 0
  · rw [h0]
    exact dvd_zero 27
  · have h2 : 2 ∣ k := heven.two_dvd
    have h2mem : 2 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, h0⟩
    have hd2 : (Nat.digits 10 (k / 2)).sum = (Nat.digits 10 k).sum := hdig 2 h2mem
    have h2d : 2 * (k / 2) = k := by first | omega | exact Nat.mul_div_cancel' h2
    have e2 : (k / 2) % 9 = k % 9 := by
      have a2 := digits_sum_mod9 (k / 2)
      have ak := digits_sum_mod9 k
      omega
    have h3 : 3 ∣ k := by first | omega | (rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have h3mem : 3 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, h0⟩
    have hd3 : (Nat.digits 10 (k / 3)).sum = (Nat.digits 10 k).sum := hdig 3 h3mem
    have h3d : 3 * (k / 3) = k := by first | omega | exact Nat.mul_div_cancel' h3
    have e3 : (k / 3) % 9 = k % 9 := by
      have a3 := digits_sum_mod9 (k / 3)
      have ak := digits_sum_mod9 k
      omega
    first | omega | (rw [Nat.dvd_iff_mod_eq_zero]; omega)
