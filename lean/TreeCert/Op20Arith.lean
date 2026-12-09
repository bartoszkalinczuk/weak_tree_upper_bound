import TreeCert.Sched4

/-! # Arithmetic for opening #20: doubling and per-family gain bounds -/

open Phase

def gapSum (N : Nat) (L : List Nat) : Nat := (L.map fun o => N - o).sum

theorem gapSum_cons (N o : Nat) (L : List Nat) : gapSum N (o :: L) = (N - o) + gapSum N L := by
  simp [gapSum]

theorem gapSum_append (N : Nat) (A B : List Nat) : gapSum N (A ++ B) = gapSum N A + gapSum N B := by
  simp [gapSum]

theorem gapSum_shift (N k : Nat) : ∀ L : List Nat, (∀ o ∈ L, o ≤ N) → gapSum (N + k) L = gapSum N L + L.length * k
  | [], _ => by simp [gapSum]
  | o :: L, h => by
    rw [gapSum_cons, gapSum_cons, gapSum_shift N k L (fun o' ho => h o' (by simp [ho]))]
    have := h o (by simp)
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- Doubling: with every phase at least `d` below the limit, the gains grow geometrically. -/
theorem run_double : ∀ (L : List Nat) (d N : Nat), (∀ o ∈ L, o + d ≤ N) →
    N + gapSum N L + d * 2 ^ L.length ≤ run L N + d * (L.length + 1)
  | [], d, N, _ => by simp [gapSum, run]
  | o :: L, d, N, h => by
    have ho := h o (by simp)
    have hL : ∀ o' ∈ L, o' + (d + (N - o)) ≤ N + (N - o) := fun o' h' => by
      have := h o' (by simp [h']); omega
    have ih := run_double L (d + (N - o)) (N + (N - o)) hL
    rw [gapSum_shift N (N - o) L (fun o' h' => by have := h o' (by simp [h']); omega)] at ih
    simp only [run, g, gapSum_cons, List.length_cons]
    generalize hP : 2 ^ L.length = P at ih ⊢
    have hP1 : 1 ≤ P := by rw [← hP]; exact Nat.one_le_two_pow
    have e4 : d * 2 ^ (L.length + 1) = d * P + d * P := by rw [Nat.pow_succ, hP, Nat.mul_two, Nat.mul_add]
    rw [e4]
    generalize L.length = m at ih ⊢
    have hgd : d ≤ N - o := by omega
    generalize N - o = gg at ih hgd ⊢
    generalize run L (N + gg) = R at ih ⊢
    have e1 : (d + gg) * P = d * P + gg * P := Nat.add_mul _ _ _
    have e2 : (d + gg) * (m + 1) = d * m + d + gg * m + gg := by rw [Nat.add_mul, Nat.mul_succ, Nat.mul_succ]; omega
    have e3 : d * (m + 1 + 1) = d * m + d + d := by rw [Nat.mul_succ, Nat.mul_succ]
    have e5 : d * P + gg ≤ gg * P + d := by
      have : (gg - d) * 1 ≤ (gg - d) * P := Nat.mul_le_mul_left _ hP1
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_one, Nat.mul_one] at this
      have := Nat.mul_le_mul_right P hgd
      omega
    have e6 : m * gg = gg * m := Nat.mul_comm _ _
    omega

/-- `Tm n = 0 + 1 + ... + (n - 1)`. -/
def Tm : Nat → Nat
  | 0 => 0
  | n + 1 => Tm n + n

/-- `Σ_{j<n} (T0 - e j)`. -/
def sumT (T0 e : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumT T0 e n + (T0 - e * n)

theorem sumT_zero (T0 n : Nat) : sumT T0 0 n = n * T0 := by
  induction n with
  | zero => simp [sumT]
  | succ n ih => simp only [sumT, ih, Nat.zero_mul, Nat.sub_zero, Nat.succ_mul]

theorem sumT_one (T0 n : Nat) : sumT T0 1 n = tsum T0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumT, ih, Nat.one_mul, tsum]

/-- A family of `n` rows, bottom offset `B0`, step `d`: row `j` (from the bottom) has `T0 - e j` tokens and
needs a credit of `j + c0` (beyond `s`), counted `w` times. -/
theorem fam_gap (w B0 d T0 e s c0 N : Nat) : ∀ n,
    (∀ j, j < n → T0 - e * j + s ≤ w * (N - (B0 + d * j)) + j + c0) →
    sumT T0 e n + n * s ≤ w * gapSum N (chain (B0 + d * (n - 1)) d n) + Tm n + n * c0
  | 0, _ => by simp [sumT, Tm, chain, gapSum]
  | n + 1, h => by
    have ih := fam_gap w B0 d T0 e s c0 N n (fun j hj => h j (by omega))
    have hn := h n (by omega)
    have hc : chain (B0 + d * (n + 1 - 1)) d (n + 1) = (B0 + d * n) :: chain (B0 + d * (n - 1)) d n := by
      cases n with
      | zero => simp [chain]
      | succ n =>
        have e : B0 + d * (n + 1 + 1 - 1) - d = B0 + d * (n + 1 - 1) := by
          simp only [Nat.add_sub_cancel, Nat.mul_succ]; omega
        rw [chain, e, show B0 + d * (n + 1 + 1 - 1) = B0 + d * (n + 1) by simp]
    rw [hc, gapSum_cons, Nat.mul_add]
    simp only [sumT, Tm, Nat.succ_mul]
    omega

theorem Tm_double : ∀ n, 2 * Tm n + n = n * n
  | 0 => rfl
  | n + 1 => by
    simp only [Tm]; have := Tm_double n
    have e : (n + 1) * (n + 1) = n * n + n + (n + 1) := by rw [Nat.succ_mul, Nat.mul_succ]
    omega

theorem Tm_mono {n k : Nat} (h : n ≤ k) : Tm n ≤ Tm k := by
  induction k with
  | zero => rw [show n = 0 by omega]; exact Nat.le_refl _
  | succ k ih =>
    rcases (by omega : n = k + 1 ∨ n ≤ k) with rfl | h'
    · exact Nat.le_refl _
    · simp only [Tm]; have := ih h'; omega

theorem pow_big : ∀ k, 9 ≤ k → 2 * (k * k) + 5 * k + 3 ≤ 2 ^ k
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h => absurd h (by decide)
  | 9, _ => by decide
  | k + 10, _ => by
    have := pow_big (k + 9) (by omega)
    rw [Nat.pow_succ]
    have e : (k + 10) * (k + 10) = (k + 9) * (k + 9) + 2 * (k + 9) + 1 := by
      rw [Nat.mul_succ, Nat.succ_mul]; omega
    omega

def countBool (k nA nB nF nR d : Nat) : Bool :=
  decide (1 ≤ k → nA ≤ k → nB + d ≤ k → nF + d ≤ k →
    (k + nA + nB + nF + nR) + 2 + Tm k + Tm nA + Tm nB + Tm nF + nB * d + nF * (1 + d) ≤
    2 ^ (k + nA + nB + nF + nR) + k)

def countAll : Bool :=
  (List.range 9).all fun k => (List.range 9).all fun nA => (List.range 9).all fun nB =>
    (List.range 9).all fun nF => (List.range 2).all fun nR => (List.range 2).all fun d =>
      countBool k nA nB nF nR d

theorem countAll_true : countAll = true := by native_decide

/-- The counting inequality behind a plane-1 move: doubling beats the deficits of the destroyed rows. -/
theorem count_ineq (k nA nB nF nR d : Nat) (hk1 : 1 ≤ k) (hA : nA ≤ k) (hB : nB + d ≤ k) (hF : nF + d ≤ k)
    (hR : nR ≤ 1) (hd : d ≤ 1) :
    (k + nA + nB + nF + nR) + 2 + Tm k + Tm nA + Tm nB + Tm nF + nB * d + nF * (1 + d) ≤
      2 ^ (k + nA + nB + nF + nR) + k := by
  by_cases hk : k < 9
  · have h := countAll_true
    simp only [countAll, List.all_eq_true, List.mem_range] at h
    have := h k hk nA (by omega) nB (by omega) nF (by omega) nR (by omega) d (by omega)
    simp only [countBool, decide_eq_true_eq] at this
    exact this hk1 hA hB hF
  · have hp := pow_big k (by omega)
    have hm : 2 ^ k ≤ 2 ^ (k + nA + nB + nF + nR) := Nat.pow_le_pow_right (by decide) (by omega)
    have t1 := Tm_mono hA
    have t2 := Tm_mono (show nB ≤ k by omega)
    have t3 := Tm_mono (show nF ≤ k by omega)
    have t4 := Tm_double k
    have m1 : nB * d ≤ nB := by
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> simp
    have m2 : nF * (1 + d) ≤ 2 * nF := by
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> simp <;> omega
    omega

def pathBool (r1 a b f nR : Nat) : Bool :=
  decide (a ≤ r1 → b ≤ r1 → f ≤ r1 →
    2 * (a + b + f + nR + r1) + 2 + Tm a + Tm b + Tm f + f + Tm r1 ≤ 2 * 2 ^ (a + b + f + nR + r1))

def pathAll : Bool :=
  (List.range 9).all fun r1 => (List.range 9).all fun a => (List.range 9).all fun b =>
    (List.range 9).all fun f => (List.range 2).all fun nR => pathBool r1 a b f nR

theorem pathAll_true : pathAll = true := by native_decide

/-- The counting inequality behind a path move in stage B. -/
theorem path_count (r1 a b f nR : Nat) (ha : a ≤ r1) (hb : b ≤ r1) (hf : f ≤ r1) (hR : nR ≤ 1) :
    2 * (a + b + f + nR + r1) + 2 + Tm a + Tm b + Tm f + f + Tm r1 ≤ 2 * 2 ^ (a + b + f + nR + r1) := by
  by_cases hk : r1 < 9
  · have h := pathAll_true
    simp only [pathAll, List.all_eq_true, List.mem_range] at h
    have := h r1 hk a (by omega) b (by omega) f (by omega) nR (by omega)
    simp only [pathBool, decide_eq_true_eq] at this
    exact this ha hb hf
  · have hp := pow_big r1 (by omega)
    have hm : 2 ^ r1 ≤ 2 ^ (a + b + f + nR + r1) := Nat.pow_le_pow_right (by decide) (by omega)
    have t1 := Tm_mono ha
    have t2 := Tm_mono hb
    have t3 := Tm_mono hf
    have t4 := Tm_double r1
    omega
