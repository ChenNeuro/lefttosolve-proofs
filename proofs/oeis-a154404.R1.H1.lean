import OMAReductions.R_oeis_a154404_R1

open OMA.S_oeis_a154404

namespace OMA.a154404sol

/-- A witness triple: `p` an odd prime, `2 ≤ s`, `1 ≤ t` and `p + Nat.fib s + catalan t = n`
gives `0 < a n`. -/
lemma a_pos {n p s t : ℕ} (hp : p.Prime) (hodd : Odd p) (hs : 2 ≤ s) (ht : 1 ≤ t)
    (hbs : s ≤ n + 1) (hbt : t ≤ n) (hsum : p + Nat.fib s + catalan t = n) : 0 < a n := by
  have hlt : p < n + 1 := by omega
  have hmem :
      (p, s, t) ∈ ((Finset.range (n + 1) ×ˢ (Finset.Icc 2 (n + 1) ×ˢ Finset.Icc 1 n)).filter
        (fun x : ℕ × ℕ × ℕ => x.1.Prime ∧ Odd x.1 ∧ x.1 + Nat.fib x.2.1 + catalan x.2.2 = n)) := by
    refine Finset.mem_filter.mpr ?_
    constructor
    · refine Finset.mem_product.mpr ?_
      constructor
      · exact Finset.mem_range.mpr hlt
      · refine Finset.mem_product.mpr ?_
        constructor
        · exact Finset.mem_Icc.mpr ⟨hs, hbs⟩
        · exact Finset.mem_Icc.mpr ⟨ht, hbt⟩
    · exact ⟨hp, hodd, hsum⟩
  change 0 < ((Finset.range (n + 1) ×ˢ (Finset.Icc 2 (n + 1) ×ˢ Finset.Icc 1 n)).filter
      (fun x : ℕ × ℕ × ℕ => x.1.Prime ∧ Odd x.1 ∧ x.1 + Nat.fib x.2.1 + catalan x.2.2 = n)).card
  exact Finset.card_pos.mpr ⟨(p, s, t), hmem⟩

/-- Offset witness: `Nat.fib s + catalan t = o` and `n - o` is a prime `≥ 3`. -/
lemma w {o s t : ℕ} (hval : Nat.fib s + catalan t = o) {n : ℕ} (hp : (n - o).Prime)
    (h3 : 3 ≤ n - o) (hs : 2 ≤ s) (ht : 1 ≤ t) (hbs : s ≤ n + 1) (hbt : t ≤ n) : 0 < a n := by
  have hodd : Odd (n - o) := by
    rcases Nat.Prime.eq_two_or_odd hp with h | h
    · omega
    · exact Nat.odd_iff.mpr h
  refine a_pos hp hodd hs ht hbs hbt ?_
  omega

lemma w2 (n : ℕ) (hp : (n - 2).Prime) (hn : 5 ≤ n) : 0 < a n :=
  w (o := 2) (s := 2) (t := 1) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

lemma w3 (n : ℕ) (hp : (n - 3).Prime) (hn : 6 ≤ n) : 0 < a n :=
  w (o := 3) (s := 3) (t := 1) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

lemma w4 (n : ℕ) (hp : (n - 4).Prime) (hn : 7 ≤ n) : 0 < a n :=
  w (o := 4) (s := 4) (t := 1) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

lemma w5 (n : ℕ) (hp : (n - 5).Prime) (hn : 8 ≤ n) : 0 < a n :=
  w (o := 5) (s := 4) (t := 2) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

lemma w6 (n : ℕ) (hp : (n - 6).Prime) (hn : 9 ≤ n) : 0 < a n :=
  w (o := 6) (s := 5) (t := 1) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

lemma w7 (n : ℕ) (hp : (n - 7).Prime) (hn : 10 ≤ n) : 0 < a n :=
  w (o := 7) (s := 5) (t := 2) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

lemma w8 (n : ℕ) (hp : (n - 8).Prime) (hn : 11 ≤ n) : 0 < a n :=
  w (o := 8) (s := 4) (t := 3) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

lemma w9 (n : ℕ) (hp : (n - 9).Prime) (hn : 12 ≤ n) : 0 < a n :=
  w (o := 9) (s := 6) (t := 1) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

lemma w10 (n : ℕ) (hp : (n - 10).Prime) (hn : 13 ≤ n) : 0 < a n :=
  w (o := 10) (s := 5) (t := 3) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

lemma w13 (n : ℕ) (hp : (n - 13).Prime) (hn : 16 ≤ n) : 0 < a n :=
  w (o := 13) (s := 6) (t := 3) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

lemma w14 (n : ℕ) (hp : (n - 14).Prime) (hn : 17 ≤ n) : 0 < a n :=
  w (o := 14) (s := 7) (t := 1) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

lemma w15 (n : ℕ) (hp : (n - 15).Prime) (hn : 18 ≤ n) : 0 < a n :=
  w (o := 15) (s := 7) (t := 2) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

lemma w16 (n : ℕ) (hp : (n - 16).Prime) (hn : 19 ≤ n) : 0 < a n :=
  w (o := 16) (s := 3) (t := 4) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

lemma w17 (n : ℕ) (hp : (n - 17).Prime) (hn : 20 ≤ n) : 0 < a n :=
  w (o := 17) (s := 4) (t := 4) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

lemma w18 (n : ℕ) (hp : (n - 18).Prime) (hn : 21 ≤ n) : 0 < a n :=
  w (o := 18) (s := 7) (t := 3) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

lemma w19 (n : ℕ) (hp : (n - 19).Prime) (hn : 22 ≤ n) : 0 < a n :=
  w (o := 19) (s := 5) (t := 4) (by decide +kernel) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)

end OMA.a154404sol

open OMA.a154404sol

theorem OMA.solution : OMA.R_oeis_a154404_R1.H1 := by
  intro n hn1 hn2
  interval_cases n
  · exact w2 5 (by norm_num) (by norm_num)
  · exact w3 6 (by norm_num) (by norm_num)
  · exact w2 7 (by norm_num) (by norm_num)
  · exact w3 8 (by norm_num) (by norm_num)
  · exact w2 9 (by norm_num) (by norm_num)
  · exact w3 10 (by norm_num) (by norm_num)
  · exact w4 11 (by norm_num) (by norm_num)
  · exact w5 12 (by norm_num) (by norm_num)
  · exact w2 13 (by norm_num) (by norm_num)
  · exact w3 14 (by norm_num) (by norm_num)
  · exact w2 15 (by norm_num) (by norm_num)
  · exact w3 16 (by norm_num) (by norm_num)
  · exact w4 17 (by norm_num) (by norm_num)
  · exact w5 18 (by norm_num) (by norm_num)
  · exact w2 19 (by norm_num) (by norm_num)
  · exact w3 20 (by norm_num) (by norm_num)
  · exact w2 21 (by norm_num) (by norm_num)
  · exact w3 22 (by norm_num) (by norm_num)
  · exact w4 23 (by norm_num) (by norm_num)
  · exact w5 24 (by norm_num) (by norm_num)
  · exact w2 25 (by norm_num) (by norm_num)
  · exact w3 26 (by norm_num) (by norm_num)
  · exact w4 27 (by norm_num) (by norm_num)
  · exact w5 28 (by norm_num) (by norm_num)
  · exact w6 29 (by norm_num) (by norm_num)
  · exact w7 30 (by norm_num) (by norm_num)
  · exact w2 31 (by norm_num) (by norm_num)
  · exact w3 32 (by norm_num) (by norm_num)
  · exact w2 33 (by norm_num) (by norm_num)
  · exact w3 34 (by norm_num) (by norm_num)
  · exact w4 35 (by norm_num) (by norm_num)
  · exact w5 36 (by norm_num) (by norm_num)
  · exact w6 37 (by norm_num) (by norm_num)
  · exact w7 38 (by norm_num) (by norm_num)
  · exact w2 39 (by norm_num) (by norm_num)
  · exact w3 40 (by norm_num) (by norm_num)
  · exact w4 41 (by norm_num) (by norm_num)
  · exact w5 42 (by norm_num) (by norm_num)
  · exact w2 43 (by norm_num) (by norm_num)
  · exact w3 44 (by norm_num) (by norm_num)
  · exact w2 45 (by norm_num) (by norm_num)
  · exact w3 46 (by norm_num) (by norm_num)
  · exact w4 47 (by norm_num) (by norm_num)
  · exact w5 48 (by norm_num) (by norm_num)
  · exact w2 49 (by norm_num) (by norm_num)
  · exact w3 50 (by norm_num) (by norm_num)
  · exact w4 51 (by norm_num) (by norm_num)
  · exact w5 52 (by norm_num) (by norm_num)
  · exact w6 53 (by norm_num) (by norm_num)
  · exact w7 54 (by norm_num) (by norm_num)
  · exact w2 55 (by norm_num) (by norm_num)
  · exact w3 56 (by norm_num) (by norm_num)
  · exact w4 57 (by norm_num) (by norm_num)
  · exact w5 58 (by norm_num) (by norm_num)
  · exact w6 59 (by norm_num) (by norm_num)
  · exact w7 60 (by norm_num) (by norm_num)
  · exact w2 61 (by norm_num) (by norm_num)
  · exact w3 62 (by norm_num) (by norm_num)
  · exact w2 63 (by norm_num) (by norm_num)
  · exact w3 64 (by norm_num) (by norm_num)
  · exact w4 65 (by norm_num) (by norm_num)
  · exact w5 66 (by norm_num) (by norm_num)
  · exact w6 67 (by norm_num) (by norm_num)
  · exact w7 68 (by norm_num) (by norm_num)
  · exact w2 69 (by norm_num) (by norm_num)
  · exact w3 70 (by norm_num) (by norm_num)
  · exact w4 71 (by norm_num) (by norm_num)
  · exact w5 72 (by norm_num) (by norm_num)
  · exact w2 73 (by norm_num) (by norm_num)
  · exact w3 74 (by norm_num) (by norm_num)
  · exact w2 75 (by norm_num) (by norm_num)
  · exact w3 76 (by norm_num) (by norm_num)
  · exact w4 77 (by norm_num) (by norm_num)
  · exact w5 78 (by norm_num) (by norm_num)
  · exact w6 79 (by norm_num) (by norm_num)
  · exact w7 80 (by norm_num) (by norm_num)
  · exact w2 81 (by norm_num) (by norm_num)
  · exact w3 82 (by norm_num) (by norm_num)
  · exact w4 83 (by norm_num) (by norm_num)
  · exact w5 84 (by norm_num) (by norm_num)
  · exact w2 85 (by norm_num) (by norm_num)
  · exact w3 86 (by norm_num) (by norm_num)
  · exact w4 87 (by norm_num) (by norm_num)
  · exact w5 88 (by norm_num) (by norm_num)
  · exact w6 89 (by norm_num) (by norm_num)
  · exact w7 90 (by norm_num) (by norm_num)
  · exact w2 91 (by norm_num) (by norm_num)
  · exact w3 92 (by norm_num) (by norm_num)
  · exact w4 93 (by norm_num) (by norm_num)
  · exact w5 94 (by norm_num) (by norm_num)
  · exact w6 95 (by norm_num) (by norm_num)
  · exact w7 96 (by norm_num) (by norm_num)
  · exact w8 97 (by norm_num) (by norm_num)
  · exact w9 98 (by norm_num) (by norm_num)
  · exact w2 99 (by norm_num) (by norm_num)
  · exact w3 100 (by norm_num) (by norm_num)
  · exact w4 101 (by norm_num) (by norm_num)
  · exact w5 102 (by norm_num) (by norm_num)
  · exact w2 103 (by norm_num) (by norm_num)
  · exact w3 104 (by norm_num) (by norm_num)
  · exact w2 105 (by norm_num) (by norm_num)
  · exact w3 106 (by norm_num) (by norm_num)
  · exact w4 107 (by norm_num) (by norm_num)
  · exact w5 108 (by norm_num) (by norm_num)
  · exact w2 109 (by norm_num) (by norm_num)
  · exact w3 110 (by norm_num) (by norm_num)
  · exact w2 111 (by norm_num) (by norm_num)
  · exact w3 112 (by norm_num) (by norm_num)
  · exact w4 113 (by norm_num) (by norm_num)
  · exact w5 114 (by norm_num) (by norm_num)
  · exact w2 115 (by norm_num) (by norm_num)
  · exact w3 116 (by norm_num) (by norm_num)
  · exact w4 117 (by norm_num) (by norm_num)
  · exact w5 118 (by norm_num) (by norm_num)
  · exact w6 119 (by norm_num) (by norm_num)
  · exact w7 120 (by norm_num) (by norm_num)
  · exact w8 121 (by norm_num) (by norm_num)
  · exact w9 122 (by norm_num) (by norm_num)
  · exact w10 123 (by norm_num) (by norm_num)
  · exact w15 124 (by norm_num) (by norm_num)
  · exact w16 125 (by norm_num) (by norm_num)
  · exact w13 126 (by norm_num) (by norm_num)
  · exact w14 127 (by norm_num) (by norm_num)
  · exact w15 128 (by norm_num) (by norm_num)
  · exact w2 129 (by norm_num) (by norm_num)
  · exact w3 130 (by norm_num) (by norm_num)
  · exact w4 131 (by norm_num) (by norm_num)
  · exact w5 132 (by norm_num) (by norm_num)
  · exact w2 133 (by norm_num) (by norm_num)
  · exact w3 134 (by norm_num) (by norm_num)
  · exact w4 135 (by norm_num) (by norm_num)
  · exact w5 136 (by norm_num) (by norm_num)
  · exact w6 137 (by norm_num) (by norm_num)
  · exact w7 138 (by norm_num) (by norm_num)
  · exact w2 139 (by norm_num) (by norm_num)
  · exact w3 140 (by norm_num) (by norm_num)
  · exact w2 141 (by norm_num) (by norm_num)
  · exact w3 142 (by norm_num) (by norm_num)
  · exact w4 143 (by norm_num) (by norm_num)
  · exact w5 144 (by norm_num) (by norm_num)
  · exact w6 145 (by norm_num) (by norm_num)
  · exact w7 146 (by norm_num) (by norm_num)
  · exact w8 147 (by norm_num) (by norm_num)
  · exact w9 148 (by norm_num) (by norm_num)
  · exact w10 149 (by norm_num) (by norm_num)
  · exact w13 150 (by norm_num) (by norm_num)
  · exact w2 151 (by norm_num) (by norm_num)
  · exact w3 152 (by norm_num) (by norm_num)
  · exact w2 153 (by norm_num) (by norm_num)
  · exact w3 154 (by norm_num) (by norm_num)
  · exact w4 155 (by norm_num) (by norm_num)
  · exact w5 156 (by norm_num) (by norm_num)
  · exact w6 157 (by norm_num) (by norm_num)
  · exact w7 158 (by norm_num) (by norm_num)
  · exact w2 159 (by norm_num) (by norm_num)
  · exact w3 160 (by norm_num) (by norm_num)
  · exact w4 161 (by norm_num) (by norm_num)
  · exact w5 162 (by norm_num) (by norm_num)
  · exact w6 163 (by norm_num) (by norm_num)
  · exact w7 164 (by norm_num) (by norm_num)
  · exact w2 165 (by norm_num) (by norm_num)
  · exact w3 166 (by norm_num) (by norm_num)
  · exact w4 167 (by norm_num) (by norm_num)
  · exact w5 168 (by norm_num) (by norm_num)
  · exact w2 169 (by norm_num) (by norm_num)
  · exact w3 170 (by norm_num) (by norm_num)
  · exact w4 171 (by norm_num) (by norm_num)
  · exact w5 172 (by norm_num) (by norm_num)
  · exact w6 173 (by norm_num) (by norm_num)
  · exact w7 174 (by norm_num) (by norm_num)
  · exact w2 175 (by norm_num) (by norm_num)
  · exact w3 176 (by norm_num) (by norm_num)
  · exact w4 177 (by norm_num) (by norm_num)
  · exact w5 178 (by norm_num) (by norm_num)
  · exact w6 179 (by norm_num) (by norm_num)
  · exact w7 180 (by norm_num) (by norm_num)
  · exact w2 181 (by norm_num) (by norm_num)
  · exact w3 182 (by norm_num) (by norm_num)
  · exact w2 183 (by norm_num) (by norm_num)
  · exact w3 184 (by norm_num) (by norm_num)
  · exact w4 185 (by norm_num) (by norm_num)
  · exact w5 186 (by norm_num) (by norm_num)
  · exact w6 187 (by norm_num) (by norm_num)
  · exact w7 188 (by norm_num) (by norm_num)
  · exact w8 189 (by norm_num) (by norm_num)
  · exact w9 190 (by norm_num) (by norm_num)
  · exact w10 191 (by norm_num) (by norm_num)
  · exact w13 192 (by norm_num) (by norm_num)
  · exact w2 193 (by norm_num) (by norm_num)
  · exact w3 194 (by norm_num) (by norm_num)
  · exact w2 195 (by norm_num) (by norm_num)
  · exact w3 196 (by norm_num) (by norm_num)
  · exact w4 197 (by norm_num) (by norm_num)
  · exact w5 198 (by norm_num) (by norm_num)
  · exact w2 199 (by norm_num) (by norm_num)
  · exact w3 200 (by norm_num) (by norm_num)
