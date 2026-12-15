import Target

open scoped BigOperators
open Finset

private noncomputable def boWeight (n : ℕ) (k : ℤ) : ℚ :=
  brentWeightedBinomial (2 * n) (n + k)

private theorem boWeight_ofNat (n k : ℕ) :
    boWeight n k = ((2 * n).choose (n + k) : ℚ) := by
  have h : 0 ≤ (n : ℤ) + k := by omega
  simp [boWeight, brentWeightedBinomial, Int.toNat_add, h]

private theorem boWeight_even (n : ℕ) (k : ℤ) : boWeight n (-k) = boWeight n k := by
  unfold boWeight brentWeightedBinomial
  by_cases hl : 0 ≤ (n : ℤ) + -k <;> by_cases hr : 0 ≤ (n : ℤ) + k
  · rw [ite_eq_left hl, ite_eq_left hr]
    congr 1
    exact Nat.choose_symm_of_eq_add (by omega)
  · rw [ite_eq_left hl, ite_eq_right hr, Nat.choose_eq_zero_of_lt (by omega)]
    rfl
  · rw [ite_eq_right hl, ite_eq_left hr, Nat.choose_eq_zero_of_lt (by omega)]
    rfl
  · omega

private theorem boFold (f : ℤ → ℚ) (even : ∀ i, f (-i) = f i) (n : ℕ) :
    ∑ i ∈ Icc (-(n : ℤ)) n, f i = f 0 + 2 * ∑ i ∈ range n, f ((i : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have interval : Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Icc (-(n : ℤ)) n)) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [interval, sum_insert, sum_insert, even, ih, sum_range_succ]
    · push_cast
      ring
    · simp
    · simp
      omega

private noncomputable def boFlux (n p : ℕ) : ℚ := ((n : ℚ) + p) * boWeight n p

private theorem boFlux_succ (n p : ℕ) (h : p ≤ n) :
    boFlux n (p + 1) = ((n : ℚ) - p) * boWeight n p := by
  unfold boFlux
  simp_rw [boWeight_ofNat]
  have hn : 2 * n - (n + p) = n - p := by omega
  have recurrence := Nat.choose_succ_right_eq (2 * n) (n + p)
  rw [hn] at recurrence
  have hcast := congrArg (fun a : ℕ => (a : ℚ)) recurrence
  push_cast [Nat.cast_sub h] at hcast ⊢
  linear_combination hcast

private theorem boFlux_boundary (n : ℕ) : boFlux n (n + 1) = 0 := by
  rw [boFlux_succ n n le_rfl]
  ring

private theorem boFlux_moment (n : ℕ) :
    2 * (∑ p ∈ range (n + 1), (p : ℚ) * boWeight n p) = boFlux n 0 := by
  rw [mul_sum]
  have term : ∀ p ∈ range (n + 1), 2 * ((p : ℚ) * boWeight n p) = boFlux n p - boFlux n (p + 1) := by
    intro p hp
    rw [boFlux_succ n p (by simpa using hp), boFlux]
    ring
  rw [sum_congr rfl term, sum_range_sub', boFlux_boundary, sub_zero]

private theorem boHalfSquare (f : ℕ → ℕ → ℚ) (symmetric : ∀ p q, f p q = f q p)
    (diagonal : ∀ p, f p p = 0) (m : ℕ) :
    ∑ p ∈ range m, ∑ q ∈ range m, f p q = 2 * ∑ p ∈ range m, ∑ q ∈ range p, f p q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ (fun p => ∑ q ∈ range (m + 1), f p q),
      sum_range_succ (fun p => ∑ q ∈ range p, f p q)]
    simp_rw [sum_range_succ (f _), sum_add_distrib, diagonal, add_zero]
    rw [ih, sum_congr rfl (fun p _ => symmetric p m)]
    ring

private theorem bwShiftTriangle (H : ℕ → ℕ → ℚ) (m : ℕ)
    (first : H 0 0 = 0) (boundary : ∀ q, H m q = 0) :
    ∑ p ∈ range m, ∑ q ∈ range p, (H p q - H (p + 1) (q + 1)) =
      ∑ p ∈ range m, H p 0 := by
  let row (p : ℕ) := ∑ q ∈ range p, H p q
  have moved (p : ℕ) : ∑ q ∈ range p, H (p + 1) (q + 1) =
      row (p + 1) - H (p + 1) 0 := by
    rw [show row (p + 1) = _ from sum_range_succ' (H (p + 1)) p]
    ring
  have each (p : ℕ) : (∑ q ∈ range p, (H p q - H (p + 1) (q + 1))) =
        row p - row (p + 1) + H (p + 1) 0 := by
    rw [sum_sub_distrib, moved, ← show row p = _ from rfl]
    ring
  have zeroRow : row 0 = 0 := by simp [row]
  have lastRow : row m = 0 := by simp [row, boundary]
  rw [sum_congr rfl (fun p _ => each p), sum_add_distrib, sum_range_sub', zeroRow, lastRow,
    sub_self, zero_add]
  have left := sum_range_succ' (fun p => H p 0) m
  have right := sum_range_succ (fun p => H p 0) m
  rw [first, add_zero] at left
  rw [boundary 0, add_zero] at right
  exact left.symm.trans right

private noncomputable def bwKernel (n : ℕ) (p q : ℤ) : ℚ :=
  boWeight n p * boWeight n q * |(p : ℚ) * (q : ℚ) * ((p : ℚ) ^ 2 - (q : ℚ) ^ 2)|

private theorem bwKernel_symm (n : ℕ) (p q : ℤ) : bwKernel n p q = bwKernel n q p := by
  unfold bwKernel
  simp only [abs_mul, abs_sub_comm ((p : ℚ) ^ 2), mul_assoc]
  ring

private theorem bwKernel_even (n : ℕ) (p q : ℤ) : bwKernel n (-p) q = bwKernel n p q := by
  simp [bwKernel, boWeight_even, abs_mul]

private theorem bwKernel_diag (n : ℕ) (p : ℤ) : bwKernel n p p = 0 := by
  simp [bwKernel]

private theorem bwKernel_even_right (n : ℕ) (p q : ℤ) : bwKernel n p (-q) = bwKernel n p q := by
  rw [bwKernel_symm n p (-q), bwKernel_even, bwKernel_symm n q p]

private theorem bwKernel_plain (n p q : ℕ) (h : q ≤ p) :
    bwKernel n p q = boWeight n p * boWeight n q * ((p : ℚ) * (q : ℚ) * ((p : ℚ) ^ 2 - (q : ℚ) ^ 2)) := by
  have hpq : (q : ℚ) ≤ p := by exact_mod_cast h
  have sign : 0 ≤ (p : ℚ) ^ 2 - (q : ℚ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (by positivity : 0 ≤ (p : ℚ) + q)]
  have productSign : 0 ≤ (p : ℚ) * (q : ℚ) * ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) :=
    mul_nonneg (by positivity) sign
  simp [bwKernel, abs_of_nonneg productSign]

private theorem bwFoldSquare (n : ℕ) :
    (∑ p ∈ Icc (-(n : ℤ)) n, ∑ q ∈ Icc (-(n : ℤ)) n, bwKernel n p q) =
      4 * (∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), bwKernel n p q) -
      4 * ∑ p ∈ range (n + 1), bwKernel n p 0 := by
  let g (p q : ℕ) := bwKernel n p q
  have foldInner (p : ℤ) : ∑ q ∈ Icc (-(n : ℤ)) n, bwKernel n p q =
      bwKernel n p 0 + 2 * ∑ q ∈ range n, bwKernel n p ((q : ℤ) + 1) :=
    boFold _ (bwKernel_even_right n p) n
  have foldOuter : ∑ p ∈ Icc (-(n : ℤ)) n, ∑ q ∈ Icc (-(n : ℤ)) n, bwKernel n p q =
      (∑ q ∈ Icc (-(n : ℤ)) n, bwKernel n 0 q) +
      2 * ∑ p ∈ range n, ∑ q ∈ Icc (-(n : ℤ)) n, bwKernel n ((p : ℤ) + 1) q :=
    boFold _ (fun p => sum_congr rfl fun q _ => bwKernel_even n p q) n
  change (∑ p ∈ Icc (-(n : ℤ)) n, ∑ q ∈ Icc (-(n : ℤ)) n, bwKernel n p q) =
    4 * (∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), g p q) -
    4 * ∑ p ∈ range (n + 1), g p 0
  rw [foldOuter]
  simp_rw [foldInner]
  have casts (p : ℕ) : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by omega
  simp_rw [casts, ← show ∀ p q : ℕ, g p q = bwKernel n p q from fun _ _ => rfl]
  simp_rw [sum_range_succ' (g _), sum_range_succ' (fun p => _), sum_add_distrib, ← mul_sum]
  simp only [g, Nat.cast_zero, bwKernel_diag, zero_add]
  simp_rw [bwKernel_symm n 0]
  ring


private noncomputable def bwPotential (n p q : ℕ) : ℚ :=
  ((p : ℚ) - q) * (2 * (p : ℚ) * q - p - q + n) * boFlux n p * boFlux n q

private theorem bwPotential_difference (n p q : ℕ) (hp : p ≤ n) (hq : q ≤ p) :
    2 * (2 * (n : ℚ) - 1) * bwKernel n p q = bwPotential n p q - bwPotential n (p + 1) (q + 1) := by
  rw [bwKernel_plain n p q hq]
  unfold bwPotential
  rw [boFlux_succ n p hp, boFlux_succ n q (hq.trans hp)]
  unfold boFlux
  push_cast
  ring

private theorem bwThirdMoment (n : ℕ) :
    2 * (∑ p ∈ range (n + 1), (p : ℚ) ^ 3 * boWeight n p) = (n : ℚ) ^ 2 * boWeight n 0 := by
  let G (p : ℕ) := ((p : ℚ) ^ 2 - p + n) * boFlux n p
  rw [mul_sum]
  have term : ∀ p ∈ range (n + 1),
      2 * ((p : ℚ) ^ 3 * boWeight n p) = G p - G (p + 1) := by
    intro p hp
    unfold G
    rw [boFlux_succ n p (by simpa using hp), boFlux]
    push_cast
    ring
  rw [sum_congr rfl term, sum_range_sub']
  rw [show G (n + 1) = 0 by simp only [G, boFlux_boundary, mul_zero], sub_zero]
  simp [G, boFlux]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  by_cases hn : n = 0
  · subst n
    norm_num
  let a0 := boWeight n 0
  let M1 := ∑ p ∈ range (n + 1), (p : ℚ) * boWeight n p
  let M3 := ∑ p ∈ range (n + 1), (p : ℚ) ^ 3 * boWeight n p
  let tri := ∑ p ∈ range (n + 1), ∑ q ∈ range p, bwKernel n p q
  have boundary : ∀ q, bwPotential n (n + 1) q = 0 := by
    intro q
    simp [bwPotential, boFlux_boundary]
  have initial : bwPotential n 0 0 = 0 := by simp [bwPotential]
  have edge : (∑ p ∈ range (n + 1), bwPotential n p 0) =
      (n : ℚ) * a0 * ((n : ℚ) ^ 2 * M1 - M3) := by
    unfold M1 M3
    simp_rw [mul_sub, mul_sum]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    simp [bwPotential, boFlux, a0]
    ring
  have linked : 2 * (2 * (n : ℚ) - 1) * tri = (n : ℚ) * a0 * ((n : ℚ) ^ 2 * M1 - M3) := by
    unfold tri
    simp_rw [mul_sum]
    calc
      _ = ∑ p ∈ range (n + 1), ∑ q ∈ range p, (bwPotential n p q - bwPotential n (p + 1) (q + 1)) := by
        apply sum_congr rfl
        intro p hp
        apply sum_congr rfl
        intro q hq
        exact bwPotential_difference n p q (by simpa using hp) (mem_range.mp hq).le
      _ = _ := (bwShiftTriangle (bwPotential n) (n + 1) initial boundary).trans edge
  have moment : 2 * M1 = (n : ℚ) * a0 := by
    simpa [M1, a0, boFlux] using boFlux_moment n
  have third : 2 * M3 = (n : ℚ) ^ 2 * a0 := bwThirdMoment n
  have evaluate : 2 * (2 * (n : ℚ) - 1) * tri = (n : ℚ) ^ 3 * ((n : ℚ) - 1) * a0 ^ 2 / 2 := by
    linear_combination linked + ((n : ℚ) ^ 3 * a0 / 2) * moment - ((n : ℚ) * a0 / 2) * third
  change (∑ p ∈ Icc (-(n : ℤ)) n, ∑ q ∈ Icc (-(n : ℤ)) n, bwKernel n p q) = _
  rw [bwFoldSquare, boHalfSquare (fun p q : ℕ => bwKernel n p q)
    (fun p q => bwKernel_symm n p q) (fun p => bwKernel_diag n p)]
  have axis : (∑ p ∈ range (n + 1), bwKernel n p 0) = 0 := by simp [bwKernel]
  rw [axis, mul_zero, sub_zero]
  change 4 * (2 * tri) = _
  have a0Eq : a0 = ((2 * n).choose n : ℚ) := by
    simpa [a0] using boWeight_ofNat n 0
  rw [← a0Eq]
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have denom : 2 * (n : ℚ) - 1 ≠ 0 := by linarith
  field_simp [denom]
  linear_combination 2 * evaluate
