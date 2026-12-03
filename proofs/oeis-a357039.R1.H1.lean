import OMAReductions.R_oeis_a357039_R1
import Mathlib

lemma a357039_ad_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    OMA.S_oeis_a357039.ad (p * q) = p + q := by
  unfold OMA.S_oeis_a357039.ad
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors, ← Finset.insert_eq,
    Finset.sum_pair hpq, Nat.factorization_mul hp.ne_zero hq.ne_zero, Nat.mul_div_cancel_left q hp.pos,
    Nat.mul_div_cancel p hq.pos]
  simp [hp.factorization, hq.factorization, Finsupp.single_apply, hpq, Ne.symm hpq]
  try omega

lemma a357039_ad_sq (p : ℕ) (hp : p.Prime) : OMA.S_oeis_a357039.ad (p * p) = 2 * p := by
  unfold OMA.S_oeis_a357039.ad
  rw [Nat.primeFactors_mul hp.ne_zero hp.ne_zero, hp.primeFactors, Finset.union_self, Finset.sum_singleton,
    Nat.factorization_mul hp.ne_zero hp.ne_zero, Nat.mul_div_cancel_left p hp.pos]
  simp [hp.factorization]
  try omega

theorem OMA.solution : OMA.R_oeis_a357039_R1.H1 := by
  intro n hn1 hn2
  interval_cases n
  · exact ⟨2 * 2, by rw [a357039_ad_sq 2 (by norm_num)]⟩
  · exact ⟨3 * 3, by rw [a357039_ad_sq 3 (by norm_num)]⟩
  · exact ⟨3 * 5, by rw [a357039_ad_pq 3 5 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 7, by rw [a357039_ad_pq 3 7 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 7, by rw [a357039_ad_pq 5 7 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 11, by rw [a357039_ad_pq 3 11 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 13, by rw [a357039_ad_pq 3 13 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 13, by rw [a357039_ad_pq 5 13 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 17, by rw [a357039_ad_pq 3 17 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 19, by rw [a357039_ad_pq 3 19 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 19, by rw [a357039_ad_pq 5 19 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 23, by rw [a357039_ad_pq 3 23 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 23, by rw [a357039_ad_pq 5 23 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 23, by rw [a357039_ad_pq 7 23 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 29, by rw [a357039_ad_pq 3 29 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 31, by rw [a357039_ad_pq 3 31 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 31, by rw [a357039_ad_pq 5 31 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 31, by rw [a357039_ad_pq 7 31 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 37, by rw [a357039_ad_pq 3 37 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 37, by rw [a357039_ad_pq 5 37 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 41, by rw [a357039_ad_pq 3 41 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 43, by rw [a357039_ad_pq 3 43 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 43, by rw [a357039_ad_pq 5 43 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 47, by rw [a357039_ad_pq 3 47 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 47, by rw [a357039_ad_pq 5 47 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 47, by rw [a357039_ad_pq 7 47 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 53, by rw [a357039_ad_pq 3 53 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 53, by rw [a357039_ad_pq 5 53 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 53, by rw [a357039_ad_pq 7 53 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 59, by rw [a357039_ad_pq 3 59 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 61, by rw [a357039_ad_pq 3 61 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 61, by rw [a357039_ad_pq 5 61 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 61, by rw [a357039_ad_pq 7 61 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 67, by rw [a357039_ad_pq 3 67 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 67, by rw [a357039_ad_pq 5 67 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 71, by rw [a357039_ad_pq 3 71 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 73, by rw [a357039_ad_pq 3 73 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 73, by rw [a357039_ad_pq 5 73 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 73, by rw [a357039_ad_pq 7 73 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 79, by rw [a357039_ad_pq 3 79 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 79, by rw [a357039_ad_pq 5 79 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 83, by rw [a357039_ad_pq 3 83 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 83, by rw [a357039_ad_pq 5 83 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 83, by rw [a357039_ad_pq 7 83 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 89, by rw [a357039_ad_pq 3 89 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 89, by rw [a357039_ad_pq 5 89 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 89, by rw [a357039_ad_pq 7 89 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨19 * 79, by rw [a357039_ad_pq 19 79 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 97, by rw [a357039_ad_pq 3 97 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 97, by rw [a357039_ad_pq 5 97 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 101, by rw [a357039_ad_pq 3 101 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 103, by rw [a357039_ad_pq 3 103 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 103, by rw [a357039_ad_pq 5 103 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 107, by rw [a357039_ad_pq 3 107 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 109, by rw [a357039_ad_pq 3 109 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 109, by rw [a357039_ad_pq 5 109 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 113, by rw [a357039_ad_pq 3 113 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 113, by rw [a357039_ad_pq 5 113 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 113, by rw [a357039_ad_pq 7 113 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨13 * 109, by rw [a357039_ad_pq 13 109 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨11 * 113, by rw [a357039_ad_pq 11 113 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨13 * 113, by rw [a357039_ad_pq 13 113 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨19 * 109, by rw [a357039_ad_pq 19 109 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 127, by rw [a357039_ad_pq 3 127 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 127, by rw [a357039_ad_pq 5 127 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 131, by rw [a357039_ad_pq 3 131 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 131, by rw [a357039_ad_pq 5 131 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 131, by rw [a357039_ad_pq 7 131 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 137, by rw [a357039_ad_pq 3 137 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 139, by rw [a357039_ad_pq 3 139 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 139, by rw [a357039_ad_pq 5 139 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 139, by rw [a357039_ad_pq 7 139 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨11 * 137, by rw [a357039_ad_pq 11 137 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨11 * 139, by rw [a357039_ad_pq 11 139 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 149, by rw [a357039_ad_pq 3 149 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 151, by rw [a357039_ad_pq 3 151 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 151, by rw [a357039_ad_pq 5 151 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 151, by rw [a357039_ad_pq 7 151 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 157, by rw [a357039_ad_pq 3 157 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 157, by rw [a357039_ad_pq 5 157 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 157, by rw [a357039_ad_pq 7 157 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 163, by rw [a357039_ad_pq 3 163 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 163, by rw [a357039_ad_pq 5 163 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 167, by rw [a357039_ad_pq 3 167 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 167, by rw [a357039_ad_pq 5 167 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 167, by rw [a357039_ad_pq 7 167 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 173, by rw [a357039_ad_pq 3 173 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 173, by rw [a357039_ad_pq 5 173 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 173, by rw [a357039_ad_pq 7 173 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 179, by rw [a357039_ad_pq 3 179 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 181, by rw [a357039_ad_pq 3 181 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 181, by rw [a357039_ad_pq 5 181 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨7 * 181, by rw [a357039_ad_pq 7 181 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨11 * 179, by rw [a357039_ad_pq 11 179 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨11 * 181, by rw [a357039_ad_pq 11 181 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 191, by rw [a357039_ad_pq 3 191 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 193, by rw [a357039_ad_pq 3 193 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨5 * 193, by rw [a357039_ad_pq 5 193 (by norm_num) (by norm_num) (by norm_num)]⟩
  · exact ⟨3 * 197, by rw [a357039_ad_pq 3 197 (by norm_num) (by norm_num) (by norm_num)]⟩
