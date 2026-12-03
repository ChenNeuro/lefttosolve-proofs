import OMAReductions.R_oeis_a120934_R1
import Mathlib

-- STEP oeis-a120934.R1.H1 : witnesses p = 2 (n = 1), p = 11 (n = 2), p = 457 (n = 3).

lemma a120934_exp_two_eq : Real.exp 2 = Real.exp 1 ^ 2 := by
  have h : (2:ℝ) = 1 + 1 := by norm_num
  rw [h, Real.exp_add]
  ring

lemma a120934_exp_three_eq : Real.exp 3 = Real.exp 1 ^ 3 := by
  have h : (3:ℝ) = 1 + 1 + 1 := by norm_num
  rw [h, Real.exp_add, Real.exp_add]
  ring

lemma a120934_exp_six_eq : Real.exp 6 = Real.exp 1 ^ 6 := by
  have h : (6:ℝ) = 1 + 1 + 1 + 1 + 1 + 1 := by norm_num
  rw [h, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  ring

lemma a120934_exp_seven_eq : Real.exp 7 = Real.exp 1 ^ 7 := by
  have h : (7:ℝ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 := by norm_num
  rw [h, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  ring

lemma a120934_two_lt_exp_one : (2:ℝ) < Real.exp 1 :=
  lt_of_lt_of_le (by norm_num : (2:ℝ) < 2.7182818283) (le_of_lt Real.exp_one_gt_d9)

lemma a120934_exp_two_le : Real.exp 2 ≤ 11 := by
  rw [a120934_exp_two_eq]
  have h : Real.exp 1 ^ 2 < (2.7182818286:ℝ) ^ 2 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have h2 : (2.7182818286:ℝ) ^ 2 ≤ 11 := by norm_num
  exact le_of_lt (lt_of_lt_of_le h h2)

lemma a120934_exp_three_gt : 11 < Real.exp 3 := by
  rw [a120934_exp_three_eq]
  have h : (2.7182818283:ℝ) ^ 3 < Real.exp 1 ^ 3 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num : (0:ℝ) ≤ 2.7182818283) (by norm_num)
  have h2 : 11 < (2.7182818283:ℝ) ^ 3 := by norm_num
  exact lt_trans h2 h

lemma a120934_exp_six_lt : Real.exp 6 < 457 := by
  rw [a120934_exp_six_eq]
  have h : Real.exp 1 ^ 6 < (2.7182818286:ℝ) ^ 6 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have h2 : (2.7182818286:ℝ) ^ 6 < 457 := by norm_num
  exact lt_trans h h2

lemma a120934_exp_seven_gt : 457 < Real.exp 7 := by
  rw [a120934_exp_seven_eq]
  have h : (2.7182818283:ℝ) ^ 7 < Real.exp 1 ^ 7 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num : (0:ℝ) ≤ 2.7182818283) (by norm_num)
  have h2 : 457 < (2.7182818283:ℝ) ^ 7 := by norm_num
  exact lt_trans h2 h

lemma a120934_log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)]
  exact a120934_two_lt_exp_one

lemma a120934_two_le_log_eleven : (2:ℝ) ≤ Real.log 11 := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 11)]
  exact a120934_exp_two_le

lemma a120934_log_eleven_lt_three : Real.log 11 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 11)]
  exact a120934_exp_three_gt

lemma a120934_six_le_log_457 : (6:ℝ) ≤ Real.log 457 := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 457)]
  exact le_of_lt a120934_exp_six_lt

lemma a120934_log_457_lt_seven : Real.log 457 < 7 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 457)]
  exact a120934_exp_seven_gt

lemma a120934_floor_log_two : Nat.floor (Real.log ((2:ℕ):ℝ)) = 0 := by
  have hge : (0:ℝ) ≤ Real.log ((2:ℕ):ℝ) := Real.log_nonneg (by norm_num)
  rw [Nat.floor_eq_iff hge]
  have h := a120934_log_two_lt_one
  constructor <;> push_cast at hge ⊢ <;> linarith

lemma a120934_floor_log_eleven : Nat.floor (Real.log ((11:ℕ):ℝ)) = 2 := by
  have hge : (0:ℝ) ≤ Real.log ((11:ℕ):ℝ) := Real.log_nonneg (by norm_num)
  rw [Nat.floor_eq_iff hge]
  have h1 := a120934_two_le_log_eleven
  have h2 := a120934_log_eleven_lt_three
  constructor <;> push_cast at hge ⊢ <;> linarith

lemma a120934_floor_log_457 : Nat.floor (Real.log ((457:ℕ):ℝ)) = 6 := by
  have hge : (0:ℝ) ≤ Real.log ((457:ℕ):ℝ) := Real.log_nonneg (by norm_num)
  rw [Nat.floor_eq_iff hge]
  have h1 := a120934_six_le_log_457
  have h2 := a120934_log_457_lt_seven
  constructor <;> push_cast at hge ⊢ <;> linarith

theorem OMA.solution : OMA.R_oeis_a120934_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · refine ⟨2, Nat.prime_two, ?_⟩
    show ((Finset.Icc 2 (2 + Nat.floor (Real.log ((2:ℕ):ℝ)))).filter Nat.Prime).card = 1
    rw [a120934_floor_log_two]
    decide +kernel
  · refine ⟨11, by norm_num, ?_⟩
    show ((Finset.Icc 11 (11 + Nat.floor (Real.log ((11:ℕ):ℝ)))).filter Nat.Prime).card = 2
    rw [a120934_floor_log_eleven]
    decide +kernel
  · refine ⟨457, by norm_num, ?_⟩
    show ((Finset.Icc 457 (457 + Nat.floor (Real.log ((457:ℕ):ℝ)))).filter Nat.Prime).card = 3
    rw [a120934_floor_log_457]
    decide +kernel
