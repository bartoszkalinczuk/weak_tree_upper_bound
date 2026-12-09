import TreeCert.PhaseAlg

/-!
# Chains of evenly spaced phases

`chain A d n = [A, A - d, …, A - (n-1) d]`: the rows of a triangle (`d = 2`) or of a quadrant
(`d = 1`), top-down. Played from a limit `N ≥ A` they add
`run (chain A d n) N + n d + (N - A + d) = N + 2^n (N - A + d)` (stated without subtraction).
-/

namespace Phase

def chain (A d : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => A :: chain (A - d) d n

theorem run_chain (d : Nat) : ∀ (n A N : Nat), A ≤ N → (n - 1) * d ≤ A →
    run (chain A d n) N + n * d + (N - A + d) = N + 2 ^ n * (N - A + d)
  | 0, A, N, _, _ => by simp [chain, run]
  | 1, A, N, hAN, _ => by simp [chain, run, g]; omega
  | n + 2, A, N, hAN, hn => by
    simp only [chain, run, g]
    have hn' : (n + 1) * d ≤ A := by simpa using hn
    have e2 : (n + 1) * d = n * d + d := Nat.succ_mul n d
    have ih := run_chain d (n + 1) (A - d) (N + (N - A)) (by omega) (by simp; omega)
    simp only [chain, run, g] at ih
    have e1 : N + (N - A) - (A - d) + d = 2 * (N - A + d) := by omega
    rw [e1] at ih
    have e4 : (n + 2) * d = n * d + d + d := by rw [Nat.succ_mul, e2]
    have e3 : 2 ^ (n + 2) * (N - A + d) = 2 ^ (n + 1) * (2 * (N - A + d)) := by
      rw [Nat.pow_succ]; grind
    rw [e4, e3]
    rw [e2] at ih
    omega

end Phase

namespace Phase

/-- `tsum m n = (m) + (m - 1) + … + (m - (n-1))` (truncated): the trees cut off a strip. -/
def tsum (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => tsum m n + (m - n)

theorem tsum_mono {m m' : Nat} (h : m ≤ m') : ∀ n, tsum m n ≤ tsum m' n
  | 0 => Nat.le_refl _
  | n + 1 => by simp only [tsum]; have := tsum_mono h n; omega

theorem tsum_exact (m : Nat) : ∀ n, n ≤ m + 1 → 2 * tsum m n + n * (n - 1) = 2 * n * m
  | 0, _ => by simp [tsum]
  | n + 1, h => by
    simp only [tsum]
    have ih := tsum_exact m n (by omega)
    have : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by
      cases n with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; grind
    grind

theorem le_two_pow : ∀ n : Nat, n + 1 ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by have := le_two_pow n; rw [Nat.pow_succ]; omega

theorem quad_le_two_pow : ∀ n : Nat, 1 ≤ n → 3 * n * n + 6 ≤ 4 * 2 ^ n + n
  | 0, h => absurd h (by decide)
  | 1, _ => by decide
  | 2, _ => by decide
  | n + 3, _ => by
    have ih := quad_le_two_pow (n + 2) (by omega)
    have : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by rw [Nat.pow_succ]; omega
    have h2 := le_two_pow (n + 2)
    grind

/-- A move `(x, y)` in a triangle strip of height `r` (offset `o`, sizes `o + a + b`, rows
`y' ≤ r`): the removed rows `r, …, y`, played first, add at least `1 +` the number of cut-off trees. -/
theorem tri_strip_move (o r x y N : Nat) (hy : 1 ≤ y) (hyr : y ≤ r) (hxy : y ≤ x)
    (hlegal : o + x + y ≤ N) (htop : o + 2 * r - 1 ≤ N) :
    N + 1 + tsum (x - y) (r - y + 1) ≤ run (chain (o + 2 * r - 1) 2 (r - y + 1)) N := by
  have hc := run_chain 2 (r - y + 1) (o + 2 * r - 1) N htop (by
    have : (r - y + 1 - 1) * 2 = 2 * (r - y) := by rw [Nat.add_sub_cancel]; omega
    omega)
  generalize hn : r - y + 1 = n at hc ⊢
  generalize hl : N - (o + 2 * r - 1) = l at hc
  have hn1 : 1 ≤ n := by omega
  -- the cut-off trees: at most tsum (l + 2n - 3) n, which is exact since l + 2n - 3 ≥ n - 1
  have hm : x - y ≤ l + 2 * n - 3 := by omega
  have hln : n ≤ l + 2 * n - 3 + 1 := by omega
  have hK := tsum_mono hm n
  have hex := tsum_exact (l + 2 * n - 3) n hln
  generalize hT : tsum (x - y) n = K at hK ⊢
  generalize hT' : tsum (l + 2 * n - 3) n = K' at hK hex
  generalize hR : run (chain (o + 2 * r - 1) 2 n) N = R at hc ⊢
  have hP1 := le_two_pow n
  have hP2 := quad_le_two_pow n hn1
  generalize hP : 2 ^ n = P at hc hP1 hP2
  have hm' : l + 2 * n - 3 + 3 = l + 2 * n := by omega
  have hprod : (2 + 2 * n) * l ≤ 2 * P * l := Nat.mul_le_mul_right l (by omega)
  have hq : 3 * n * n = 3 * (n * n) := Nat.mul_assoc 3 n n
  rw [hq] at hP2
  generalize hmm : l + 2 * n - 3 = m at hex hm'
  -- expand the products into atoms
  have e1 : P * (l + 2) = P * l + 2 * P := by rw [Nat.mul_add]; omega
  have e2 : 2 * n * m + 6 * n = 2 * (n * l) + 4 * (n * n) := by
    have : 2 * n * (m + 3) = 2 * n * (l + 2 * n) := by rw [hm']
    have h1 : 2 * n * (m + 3) = 2 * n * m + 6 * n := by rw [Nat.mul_add]; omega
    have h2 : 2 * n * (l + 2 * n) = 2 * (n * l) + 4 * (n * n) := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm n 2 n]; omega
    omega
  have hsub : n * (n - 1) + n = n * n := by
    cases n with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, Nat.mul_succ]
  have e3 : (2 + 2 * n) * l = 2 * l + 2 * (n * l) := by rw [Nat.add_mul, Nat.mul_assoc]
  have e4 : 2 * P * l = 2 * (P * l) := Nat.mul_assoc 2 P l
  have e5 : 2 * n * m = 2 * (n * m) := Nat.mul_assoc 2 n m
  rw [e1] at hc
  rw [e3, e4] at hprod
  rw [e5] at hex e2
  generalize n * l = A1 at *
  generalize n * n = A2 at *
  generalize P * l = A3 at *
  generalize n * m = A4 at *
  generalize n * (n - 1) = A5 at *
  omega

namespace Phase

theorem pow_ineq_a : ∀ n : Nat, 1 ≤ n → 2 * n * n + 5 ≤ 3 * 2 ^ n + n
  | 0, h => absurd h (by decide)
  | 1, _ => by decide
  | n + 2, _ => by
    have ih := pow_ineq_a (n + 1) (by omega)
    have e0 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    have e1 : 2 * (n + 2) * (n + 2) = 2 * (n * n) + 8 * n + 8 := by grind
    have e2 : 2 * (n + 1) * (n + 1) = 2 * (n * n) + 4 * n + 2 := by grind
    rw [e1, e0]; rw [e2] at ih
    have hq : n ≤ n * n := Nat.le_mul_self n
    generalize n * n = q at *
    generalize 2 ^ (n + 1) = P at *
    omega

theorem pow_ineq_b : ∀ n : Nat, 1 ≤ n → 2 * n * n + n + 5 ≤ 4 * 2 ^ n
  | 0, h => absurd h (by decide)
  | 1, _ => by decide
  | n + 2, _ => by
    have ih := pow_ineq_b (n + 1) (by omega)
    have e0 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    have e1 : 2 * (n + 2) * (n + 2) = 2 * (n * n) + 8 * n + 8 := by grind
    have e2 : 2 * (n + 1) * (n + 1) = 2 * (n * n) + 4 * n + 2 := by grind
    rw [e1, e0]; rw [e2] at ih
    have hq : n ≤ n * n := Nat.le_mul_self n
    generalize n * n = q at *
    generalize 2 ^ (n + 1) = P at *
    omega

theorem pow_ineq_c : ∀ n : Nat, 1 ≤ n → n * n + 2 ≤ 2 ^ n + n
  | 0, h => absurd h (by decide)
  | 1, _ => by decide
  | 2, _ => by decide
  | n + 3, _ => by
    have ih := pow_ineq_c (n + 2) (by omega)
    have e0 : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by rw [Nat.pow_succ]; omega
    have e1 : (n + 3) * (n + 3) = n * n + 6 * n + 9 := by grind
    have e2 : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by grind
    rw [e1, e0]; rw [e2] at ih
    have hq : n ≤ n * n := Nat.le_mul_self n
    generalize n * n = q at *
    generalize 2 ^ (n + 2) = P at *
    omega

theorem tsum_le_succ (m : Nat) : ∀ n, tsum m n ≤ tsum m (n + 1) := fun n => by
  simp only [tsum]; omega

theorem tsum_mono_n (m : Nat) {n n' : Nat} (h : n ≤ n') : tsum m n ≤ tsum m n' := by
  induction n' with
  | zero => have : n = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge n (k + 1) with h' | h'
    · exact Nat.le_trans (ih (by omega)) (tsum_le_succ m k)
    · have : n = k + 1 := by omega
      subst this; exact Nat.le_refl _

/-- `2 * tsum m m = m * (m + 1)`. -/
theorem tsum_diag (m : Nat) : 2 * tsum m m = m * (m + 1) := by
  have := tsum_exact m m (by omega)
  cases m with
  | zero => simp [tsum]
  | succ k =>
    simp only [Nat.add_sub_cancel] at this
    grind

/-- First move `(x, y)` into a full triangle entered at limit `N`: its virtual rows `H, …, y`
(`H = (N - o) / 2`), played first, add at least `1 + T(x - y)`, the trees cut off. -/
theorem tri_full_move (o x y N : Nat) (hy : 1 ≤ y) (hxy : y ≤ x) (hlegal : o + x + y ≤ N) :
    N + 1 + tsum (x - y) (x - y) ≤
      run (chain (o + 2 * ((N - o) / 2) - 1) 2 ((N - o) / 2 - y + 1)) N := by
  generalize hH : (N - o) / 2 = H
  have hyH : y ≤ H := by omega
  have he : N - o - 2 * H ≤ 1 := by omega
  have hc := run_chain 2 (H - y + 1) (o + 2 * H - 1) N (by omega) (by
    have : (H - y + 1 - 1) * 2 = 2 * (H - y) := by rw [Nat.add_sub_cancel]; omega
    omega)
  generalize hn : H - y + 1 = n at hc ⊢
  have hn1 : 1 ≤ n := by omega
  generalize he' : N - o - 2 * H = e at he
  have hl : N - (o + 2 * H - 1) + 2 = e + 3 := by omega
  rw [hl] at hc
  -- cut-off trees: x - y ≤ e + 2n - 2, and T is monotone
  have hm : x - y ≤ e + 2 * n - 2 := by omega
  have hK : tsum (x - y) (x - y) ≤ tsum (e + 2 * n - 2) (e + 2 * n - 2) :=
    Nat.le_trans (tsum_mono hm _) (tsum_mono_n _ hm)
  have hd := tsum_diag (e + 2 * n - 2)
  generalize tsum (x - y) (x - y) = K at hK ⊢
  generalize tsum (e + 2 * n - 2) (e + 2 * n - 2) = K' at hK hd
  generalize run (chain (o + 2 * H - 1) 2 n) N = R at hc ⊢
  have ha := pow_ineq_a n hn1
  have hb := pow_ineq_b n hn1
  generalize 2 ^ n = P at hc ha hb
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · have : 0 + 2 * (k + 1) - 2 = 2 * k := by omega
    rw [this] at hd
    grind
  · have : 1 + 2 * (k + 1) - 2 = 2 * k + 1 := by omega
    rw [this] at hd
    grind

/-- Row move `(s, x)` in an opened quadrant (rows `R, …, 1` with offsets `x + o + Cr`): the removed
rows `R, …, x` (`n` of them, top offset `A`, top length `l = N - A`) add at least `1 + n * s0` where
`s0 ≤ l + n - 2` bounds the trees cut off each row. Column moves are the same statement. -/
theorem quad_rows_move (A n N s0 : Nat) (hn : 1 ≤ n) (hA : A ≤ N) (hnA : n - 1 ≤ A)
    (hs : s0 + 2 ≤ N - A + n) :
    N + 1 + n * s0 ≤ run (chain A 1 n) N := by
  have hc := run_chain 1 n A N hA (by omega)
  generalize hl : N - A = l at hc hs
  generalize run (chain A 1 n) N = R at hc ⊢
  have hp := pow_ineq_c n hn
  have hP := le_two_pow n
  generalize hPP : 2 ^ n = P at hc hp hP
  have h1 : n * s0 + 2 * n ≤ n * (l + n) := by
    have := Nat.mul_le_mul_left n hs; rw [Nat.mul_add] at this; omega
  have h2 : (n + 1) * l ≤ P * l := Nat.mul_le_mul_right l hP
  have e1 : n * (l + n) = n * l + n * n := Nat.mul_add n l n
  have e2 : (n + 1) * l = n * l + l := by rw [Nat.add_mul, Nat.one_mul]
  have e3 : P * (l + 1) = P * l + P := by rw [Nat.mul_add, Nat.mul_one]
  have e4 : n * 1 = n := Nat.mul_one n
  rw [e1] at h1; rw [e2] at h2; rw [e3, e4] at hc
  generalize n * s0 = a at *
  generalize n * l = b at *
  generalize n * n = q at *
  generalize P * l = c at *
  omega

/-- Ray move at `v` (sizes `o + 1, o + 2, …`): the ray's phase pays for the `v - 1` smaller trees. -/
theorem ray_move (o v N : Nat) (hv : 1 ≤ v) (hlegal : o + v ≤ N) :
    N + 1 + (v - 1) ≤ run [o] N := by
  show N + 1 + (v - 1) ≤ N + (N - o)
  omega

end Phase
