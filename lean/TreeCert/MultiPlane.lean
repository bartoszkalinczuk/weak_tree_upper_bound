import TreeCert.PathKill

/-!
# Several planes played in a fixed order (Theorem A)

Generic phase lemmas: moving a block of small phases behind larger ones only lowers the run
(`run_swap_block`), dropping phases only lowers it (`run_sublist`), and a move that destroys a
prefix of each family of a fixed schedule is paid for when the destroyed phases, played first,
gain `1 +` the number of cut-off trees (`merge_bound`).
-/

namespace Phase

theorem run_swap_one {a : Nat} : ∀ (D : List Nat), (∀ b ∈ D, a ≤ b) → ∀ Z, run (D ++ [a]) Z ≤ run (a :: D) Z
  | [], _, Z => Nat.le_refl _
  | b :: D, h, Z => by
    show run (D ++ [a]) (g b Z) ≤ run D (g b (g a Z))
    have ih := run_swap_one D (fun c hc => h c (by simp [hc])) (g b Z)
    have hs := swap' (h b (by simp)) Z
    exact Nat.le_trans ih (run_mono D hs)

/-- Small phases first is better: if every phase of `K` is at most every phase of `D`. -/
theorem run_swap_block (D : List Nat) : ∀ (K : List Nat), (∀ a ∈ K, ∀ b ∈ D, a ≤ b) → ∀ Z,
    run (D ++ K) Z ≤ run (K ++ D) Z
  | [], _, Z => by simp
  | a :: K, h, Z => by
    have h1 := run_swap_one D (h a (by simp)) Z
    have ih := run_swap_block D K (fun a' ha' b hb => h a' (by simp [ha']) b hb) (g a Z)
    rw [show D ++ a :: K = (D ++ [a]) ++ K by simp, run_append]
    calc run K (run (D ++ [a]) Z) ≤ run K (run (a :: D) Z) := run_mono K h1
      _ = run (D ++ K) (g a Z) := by rw [run_append]; rfl
      _ ≤ run (K ++ D) (g a Z) := ih

theorem run_sublist {L L' : List Nat} (h : L'.Sublist L) : ∀ Z, run L' Z ≤ run L Z := by
  induction h with
  | slnil => intro Z; exact Nat.le_refl _
  | cons a _ ih => intro Z; exact Nat.le_trans (ih Z) (run_mono _ (le_g a Z))
  | cons_cons a _ ih => intro Z; exact ih (g a Z)

/-- Kept phases of a block are at most the destroyed phases of every later block. -/
def BlockOrd (B : List (List Nat × List Nat)) : Prop :=
  B.Pairwise fun p q => ∀ a ∈ p.2, ∀ b ∈ q.1, a ≤ b

theorem run_exchange : ∀ (B : List (List Nat × List Nat)), BlockOrd B → ∀ Z,
    run (B.flatMap (·.1) ++ B.flatMap (·.2)) Z ≤ run (B.flatMap fun b => b.1 ++ b.2) Z
  | [], _, Z => by simp
  | (D, K) :: B, hord, Z => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hord
    have hsw := run_swap_block (B.flatMap (·.1)) K (fun a ha b hb => by
      obtain ⟨q, hq, hb'⟩ := List.mem_flatMap.mp hb
      exact h1 q hq a ha b hb') (run D Z)
    have ih := run_exchange B h2 (run K (run D Z))
    simp only [List.flatMap_cons, List.append_assoc, run_append] at hsw ih ⊢
    exact Nat.le_trans (run_mono _ hsw) ih

/-- A move that destroys the prefixes `D` of a schedule of blocks and creates `E` tokens is paid
for when the destroyed phases, played first from `N`, reach `N + E`. -/
theorem merge_bound (B : List (List Nat × List Nat)) (hord : BlockOrd B) (N E : Nat)
    (h : N + E ≤ run (B.flatMap (·.1)) N) :
    run (B.flatMap (·.2)) (N + E) ≤ run (B.flatMap fun b => b.1 ++ b.2) N := by
  have := run_exchange B hord N
  rw [run_append] at this
  exact Nat.le_trans (run_mono _ h) this

/-- Every phase of `L` playable at `Z`: shifting the start by `δ` shifts the end by `2^|L| δ`. -/
theorem run_shift : ∀ (L : List Nat) (Z δ : Nat), (∀ o ∈ L, o ≤ Z) → run L (Z + δ) = run L Z + 2 ^ L.length * δ
  | [], Z, δ, _ => by simp [run]
  | o :: L, Z, δ, h => by
    have ho := h o (by simp)
    show run L (g o (Z + δ)) = run L (g o Z) + 2 ^ (L.length + 1) * δ
    have e : g o (Z + δ) = g o Z + 2 * δ := by unfold g; omega
    rw [e, run_shift L (g o Z) (2 * δ) (fun o' h' => Nat.le_trans (h o' (by simp [h'])) (le_g o Z)),
      Nat.pow_succ, Nat.mul_assoc]

theorem gain_append_exact (A B : List Nat) (N : Nat) (hB : ∀ o ∈ B, o ≤ N) :
    run (A ++ B) N = run B N + 2 ^ B.length * (run A N - N) := by
  rw [run_append]
  have := le_run A N
  have e : run A N = N + (run A N - N) := by omega
  conv => lhs; rw [e]
  exact run_shift B N _ hB

theorem run_translate : ∀ (L : List Nat) (Z c : Nat), run (L.map (· + c)) (Z + c) = run L Z + c
  | [], _, _ => rfl
  | o :: L, Z, c => by
    show run (L.map (· + c)) (g (o + c) (Z + c)) = run L (g o Z) + c
    have e : g (o + c) (Z + c) = g o Z + c := by unfold g; omega
    rw [e, run_translate L]

theorem mem_chain {A d b : Nat} : ∀ {n : Nat}, b ∈ chain A d n → A - (n - 1) * d ≤ b ∧ b ≤ A
  | 0, h => by simp [chain] at h
  | n + 1, h => by
    simp only [chain, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
    · have := mem_chain h
      refine ⟨?_, by omega⟩
      have e : (n + 1 - 1) * d = (n - 1) * d + d ∨ n = 0 := by
        rcases n with _ | n
        · right; rfl
        · left; simp [Nat.add_mul]
      rcases e with e | rfl
      · rw [e]; omega
      · simp [chain] at h

theorem chain_translate (d c : Nat) : ∀ (n A : Nat), (n - 1) * d ≤ A →
    chain (A + c) d n = (chain A d n).map (· + c)
  | 0, _, _ => rfl
  | 1, A, _ => by simp [chain]
  | n + 2, A, h => by
    simp only [chain, List.map_cons] at h ⊢
    have hd : d ≤ A := Nat.le_trans (by simp [Nat.add_mul]) h
    have e : A + c - d = A - d + c := by omega
    have h' : (n + 1 - 1) * d ≤ A - d := by
      have : (n + 2 - 1) * d = (n + 1 - 1) * d + d := by simp [Nat.add_mul]
      omega
    have := chain_translate d c (n + 1) (A - d) h'
    simp only [chain, List.map_cons] at this
    rw [e, this]

theorem length_chain (A d : Nat) : ∀ n, (chain A d n).length = n
  | 0 => rfl
  | n + 1 => by simp [chain, length_chain _ d n]

end Phase

/-! ## Planes in a fixed order -/

namespace MP

open Phase

/-- Height of plane `t` (offset `t`): a strip of height `r`, or the full plane entered at `Z`. -/
def ht (t : Nat) : Option Nat → Nat → Nat
  | none, Z => (Z - t) / 2
  | some r, _ => r

def rows (t : Nat) (r : Option Nat) (Z : Nat) : List Nat := chain (t + 2 * ht t r Z - 1) 2 (ht t r Z)

/-- Value of the plane-ordered strategy: the planes in list order, each from the limit reached. -/
def fin : List (Nat × Option Nat) → Nat → Nat
  | [], Z => Z
  | p :: L, Z => fin L (run (rows p.1 p.2 Z) Z)

def cut (y : Nat) : Option Nat → Option Nat
  | none => some (y - 1)
  | some r => some (min r (y - 1))

/-- Destroyed rows `y, y+1, …` of plane `t` entered at `Z`. -/
def drows (t y : Nat) (r : Option Nat) (Z : Nat) : List Nat := chain (t + 2 * ht t r Z - 1) 2 (ht t r Z + 1 - y)

theorem fin_append : ∀ (A B : List (Nat × Option Nat)) (Z : Nat), fin (A ++ B) Z = fin B (fin A Z)
  | [], _, _ => rfl
  | _p :: A, B, _Z => fin_append A B _

theorem ht_mono (t : Nat) (r : Option Nat) {Z Z' : Nat} (h : Z ≤ Z') : ht t r Z ≤ ht t r Z' := by
  cases r with
  | none => exact Nat.div_le_div_right (by omega)
  | some r => exact Nat.le_refl _

theorem rows_grows (t : Nat) (r : Option Nat) {Z Z' : Nat} (h : Z ≤ Z') :
    ∃ D, rows t r Z' = D ++ rows t r Z := by
  cases r with
  | none => exact triRows_grows t Z' Z h
  | some r => exact ⟨[], rfl⟩

theorem run_rows_mono (t : Nat) (r : Option Nat) {Z Z' : Nat} (h : Z ≤ Z') :
    run (rows t r Z) Z ≤ run (rows t r Z') Z' := by
  obtain ⟨D, hD⟩ := rows_grows t r h
  rw [hD, run_append]
  exact Nat.le_trans (run_mono _ h) (run_mono _ (le_run D Z'))

theorem fin_mono : ∀ (L : List (Nat × Option Nat)) {Z Z' : Nat}, Z ≤ Z' → fin L Z ≤ fin L Z'
  | [], _, _, h => h
  | p :: L, _, _, h => fin_mono L (run_rows_mono p.1 p.2 h)

theorem le_fin : ∀ (L : List (Nat × Option Nat)) (Z : Nat), Z ≤ fin L Z
  | [], _ => Nat.le_refl _
  | _p :: L, Z => Nat.le_trans (le_run _ Z) (le_fin L _)

theorem rows_split (t y : Nat) (r : Option Nat) (Z : Nat) (hy : 1 ≤ y)
    (hfull : r = none → y - 1 ≤ ht t r Z) :
    rows t r Z = drows t y r Z ++ rows t (cut y r) 0 := by
  have hcut : ht t (cut y r) 0 = min (ht t r Z) (y - 1) := by
    cases r with
    | none => simp [cut, ht] at hfull ⊢; omega
    | some r => rfl
  unfold rows drows
  rw [hcut]
  generalize ht t r Z = h
  have e : h = (h + 1 - y) + min h (y - 1) := by omega
  generalize h + 1 - y = k at e
  generalize min h (y - 1) = m at e
  subst e
  rw [chain_append]
  have e2 : t + 2 * (k + m) - 1 - k * 2 = t + 2 * m - 1 := by omega
  rw [e2]

/-- The schedule split into destroyed and kept rows, at the actual entry limits. -/
def blocks (y : Nat) : List (Nat × Option Nat) → Nat → List (List Nat × List Nat)
  | [], _ => []
  | p :: L, Z => (drows p.1 y p.2 Z, rows p.1 (cut y p.2) 0) :: blocks y L (run (rows p.1 p.2 Z) Z)

theorem fin_blocks (y : Nat) (hy : 1 ≤ y) : ∀ (L : List (Nat × Option Nat)) (Z : Nat),
    (∀ p ∈ L, p.2 = none → p.1 + 2 * (y - 1) ≤ Z) →
    fin L Z = run ((blocks y L Z).flatMap fun b => b.1 ++ b.2) Z
  | [], _, _ => rfl
  | p :: L, Z, h => by
    simp only [fin, blocks, List.flatMap_cons, run_append]
    have hs := rows_split p.1 y p.2 Z hy (fun hn => by
      have := h p (by simp) hn; rw [hn]; simp only [ht]; omega)
    rw [← run_append (drows p.1 y p.2 Z), ← hs]
    exact fin_blocks y hy L _ fun q hq hn => Nat.le_trans (h q (by simp [hq]) hn) (le_run _ Z)

theorem fin_cut (y : Nat) : ∀ (L : List (Nat × Option Nat)) (Z Z' : Nat),
    fin (L.map fun p => (p.1, cut y p.2)) Z' = run ((blocks y L Z).flatMap (·.2)) Z'
  | [], _, _ => rfl
  | p :: L, Z, Z' => by
    simp only [List.map_cons, fin, blocks, List.flatMap_cons, run_append]
    have : rows p.1 (cut y p.2) Z' = rows p.1 (cut y p.2) 0 := by
      unfold rows; cases p.2 <;> rfl
    rw [this]
    exact fin_cut y L _ _

theorem drows_sub (t y : Nat) (r : Option Nat) {N Z : Nat} (hNZ : N ≤ Z)
    (hfull : r = none → t + 2 * (y - 1) ≤ N) : (drows t y r N).Sublist (drows t y r Z) := by
  cases r with
  | some r => exact List.Sublist.refl _
  | none =>
    have h1 := hfull rfl
    unfold drows
    simp only [ht]
    have hH : (N - t) / 2 ≤ (Z - t) / 2 := Nat.div_le_div_right (by omega)
    have hHy : y - 1 ≤ (N - t) / 2 := by omega
    generalize (N - t) / 2 = a at hH hHy
    generalize (Z - t) / 2 = b at hH
    have e : b + 1 - y = (b - a) + (a + 1 - y) := by omega
    rw [e, chain_append]
    have e2 : t + 2 * b - 1 - (b - a) * 2 = t + 2 * a - 1 := by
      have : (b - a) * 2 = 2 * b - 2 * a := by rw [Nat.sub_mul]; omega
      omega
    rw [e2]
    exact List.sublist_append_right _ _

theorem blocks_sub (y : Nat) : ∀ (L : List (Nat × Option Nat)) (N Z : Nat), N ≤ Z →
    (∀ p ∈ L, p.2 = none → p.1 + 2 * (y - 1) ≤ N) →
    (L.flatMap fun p => drows p.1 y p.2 N).Sublist ((blocks y L Z).flatMap (·.1))
  | [], _, _, _, _ => List.Sublist.slnil
  | p :: L, N, Z, hNZ, h => by
    simp only [List.flatMap_cons, blocks]
    exact List.Sublist.append (drows_sub p.1 y p.2 hNZ (h p (by simp)))
      (blocks_sub y L N _ (Nat.le_trans hNZ (le_run _ Z)) fun q hq => h q (by simp [hq]))

theorem mem_kept {t y : Nat} {r : Option Nat} {a : Nat} (hy : 1 ≤ y) (h : a ∈ rows t (cut y r) 0) :
    a + 2 ≤ t + 2 * y - 1 := by
  unfold rows at h
  have hm := mem_chain h
  have hlen : 0 < ht t (cut y r) 0 := by
    rcases Nat.eq_zero_or_pos (ht t (cut y r) 0) with h0 | h0
    · rw [h0] at h; simp [chain] at h
    · exact h0
  have : ht t (cut y r) 0 ≤ y - 1 := by cases r <;> simp [cut, ht] <;> omega
  omega

theorem mem_drows {t y : Nat} {r : Option Nat} {Z b : Nat} (h : b ∈ drows t y r Z) : t + 2 * y - 1 ≤ b := by
  unfold drows at h
  have hm := mem_chain h
  have hlen : 0 < ht t r Z + 1 - y := by
    rcases Nat.eq_zero_or_pos (ht t r Z + 1 - y) with h0 | h0
    · rw [h0] at h; simp [chain] at h
    · exact h0
  have : (ht t r Z + 1 - y - 1) * 2 = 2 * ht t r Z - 2 * y := by
    rw [Nat.sub_mul]; omega
  omega

theorem blocks_ord (y : Nat) (hy : 1 ≤ y) : ∀ (L : List (Nat × Option Nat)) (Z : Nat),
    L.Pairwise (fun p q => p.1 ≤ q.1 + 2) → BlockOrd (blocks y L Z)
  | [], _, _ => List.Pairwise.nil
  | p :: L, Z, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    refine List.Pairwise.cons ?_ (blocks_ord y hy L _ h2)
    intro q hq a ha b hb
    -- q is the block of some later plane
    suffices key : ∀ (L : List (Nat × Option Nat)) Z, (∀ p' ∈ L, p.1 ≤ p'.1 + 2) → q ∈ blocks y L Z → a ≤ b from
      key L _ h1 hq
    intro L
    induction L with
    | nil => intro Z _ hq; simp [blocks] at hq
    | cons p' L ih =>
      intro Z hle hq
      simp only [blocks, List.mem_cons] at hq
      rcases hq with rfl | hq
      · have := mem_kept hy ha
        have := mem_drows hb
        have := hle p' (by simp)
        omega
      · exact ih _ (fun p'' h'' => hle p'' (by simp [h''])) hq

/-- A move in row `y` that destroys rows `y, …` of the planes `hi` (processed first): paid for when the
destroyed rows at `N`, played first, reach `N + E`. -/
theorem vmove_bound (y : Nat) (hy : 1 ≤ y) (hi lo : List (Nat × Option Nat)) (N E : Nat)
    (hord : hi.Pairwise (fun p q => p.1 ≤ q.1 + 2))
    (hfull : ∀ p ∈ hi, p.2 = none → p.1 + 2 * (y - 1) ≤ N)
    (hgain : N + E ≤ run (hi.flatMap fun p => drows p.1 y p.2 N) N) :
    fin ((hi.map fun p => (p.1, cut y p.2)) ++ lo) (N + E) ≤ fin (hi ++ lo) N := by
  rw [fin_append, fin_append]
  refine fin_mono lo ?_
  rw [fin_cut y hi N, fin_blocks y hy hi N hfull]
  refine merge_bound _ (blocks_ord y hy hi N hord) N E ?_
  exact Nat.le_trans hgain (run_sublist (blocks_sub y hi N N (Nat.le_refl _) hfull) N)

end MP

namespace MP

open Phase

theorem two_mul_le_pow : ∀ n : Nat, 2 * n ≤ 2 ^ n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have := two_mul_le_pow (n + 1)
    rw [Nat.pow_succ]; omega

theorem tsum_le_diag (m : Nat) : ∀ n, tsum m n ≤ tsum m m := by
  intro n
  rcases Nat.le_total n m with h | h
  · exact Phase.tsum_mono_n m h
  · obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
    clear h
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      show tsum m (m + k + 1) ≤ _
      simp only [tsum]
      have : m - (m + k) = 0 := by omega
      omega

/-- A higher plane's destroyed strip rows `r, …, y` (`n` of them), doubled `k ≥ n` times by the rows
played after them, pay for its cut-off trees. -/
theorem hi_strip_pay (s t r x y N k : Nat) (hy : 1 ≤ y) (hxy : y ≤ x) (hlegal : s + x + y ≤ N)
    (ht : t ≤ s + 2) (htop : t + 2 * r ≤ N) (hk : r + 1 - y ≤ k) :
    tsum (x - y) (r + 1 - y) ≤ 2 ^ k * (run (chain (t + 2 * r - 1) 2 (r + 1 - y)) N - N) := by
  generalize hn : r + 1 - y = n at hk ⊢
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp [tsum]
  have hc := run_chain 2 n (t + 2 * r - 1) N (by omega) (by
    have : (n - 1) * 2 = 2 * n - 2 := by rw [Nat.sub_mul]; omega
    omega)
  have hd : N - (t + 2 * r - 1) + 2 = (N - t - 2 * r) + 3 := by omega
  rw [hd] at hc
  generalize hdd : N - t - 2 * r = d at hc
  have hA : x - y ≤ d + 2 * n := by omega
  have hT : tsum (x - y) n ≤ n * (d + 2 * n) :=
    Nat.le_trans (tsum_le_mul _ n) (Nat.mul_le_mul_left n hA)
  have hPk : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hP2 := two_mul_le_pow n
  generalize run (chain (t + 2 * r - 1) 2 n) N = R at hc ⊢
  generalize hP : 2 ^ n = P at hc hPk hP2
  -- gain = (P - 1)(d + 3) - 2n ≥ n (d + 1)
  have hg : n * (d + 1) ≤ R - N := by
    have h1 : (n + 1) * (d + 3) ≤ P * (d + 3) := Nat.mul_le_mul_right _ (by omega)
    have e1 : (n + 1) * (d + 3) = n * d + 3 * n + d + 3 := by grind
    have e2 : n * (d + 1) = n * d + n := by grind
    rw [e1] at h1; rw [e2]
    generalize P * (d + 3) = Q at hc h1
    generalize n * d = q at *
    omega
  have h2 : n * (d + 2 * n) ≤ P * (n * (d + 1)) := by
    have h3 : (2 * n) * (n * (d + 1)) ≤ P * (n * (d + 1)) := Nat.mul_le_mul_right _ hP2
    have e3 : (2 * n) * (n * (d + 1)) = 2 * (n * n * d) + 2 * (n * n) := by grind
    have e4 : n * (d + 2 * n) = n * d + 2 * (n * n) := by grind
    have h5 : n * d ≤ (n * n) * d := Nat.mul_le_mul_right d (Nat.le_mul_self n)
    have e5 : (n * n) * d = n * n * d := rfl
    rw [e3] at h3; rw [e4]
    generalize n * n * d = q1 at *
    generalize n * n = q2 at *
    omega
  have h4 : P * (n * (d + 1)) ≤ P * (R - N) := Nat.mul_le_mul_left P hg
  have h5 : P * (R - N) ≤ 2 ^ k * (R - N) := Nat.mul_le_mul_right _ hPk
  omega

theorem pow_ineq_mp : ∀ n : Nat, 7 ≤ n → 6 * (n * n) + 4 ≤ 3 * 2 ^ n + n
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h => absurd h (by decide)
  | 7, _ => by decide
  | n + 8, _ => by
    have ih := pow_ineq_mp (n + 7) (by omega)
    have e1 : (n + 8) * (n + 8) = n * n + 16 * n + 64 := by grind
    have e2 : (n + 7) * (n + 7) = n * n + 14 * n + 49 := by grind
    have e0 : 2 ^ (n + 8) = 2 * 2 ^ (n + 7) := by rw [Nat.pow_succ]; omega
    rw [e1, e0]; rw [e2] at ih
    have : 7 * 7 ≤ n * n + 14 * n + 49 := by omega
    generalize n * n = q at *
    generalize 2 ^ (n + 7) = P at *
    omega

/-- Full plane `s` with a long destroyed part pays three times the cut-off trees of a full plane. -/
theorem full_big_pay (s x y N : Nat) (hy : 1 ≤ y) (hxy : y ≤ x) (hlegal : s + x + y ≤ N)
    (hbig : 12 ≤ N - s - 2 * y) :
    N + 1 + 3 * tsum (x - y) (x - y) ≤ run (drows s y none N) N := by
  unfold drows
  simp only [ht]
  generalize hH : (N - s) / 2 = H
  have hyH : y ≤ H := by omega
  have he : N - s - 2 * H ≤ 1 := by omega
  have hc := run_chain 2 (H + 1 - y) (s + 2 * H - 1) N (by omega) (by
    have : (H + 1 - y - 1) * 2 = 2 * (H - y) := by rw [Nat.sub_mul]; omega
    omega)
  generalize hn : H + 1 - y = n at hc ⊢
  have hn7 : 7 ≤ n := by omega
  have hl : N - (s + 2 * H - 1) + 2 ≥ 3 := by omega
  -- cut-off trees: x - y ≤ 2n - 1
  have hm : x - y ≤ 2 * n - 1 := by omega
  have hK : tsum (x - y) (x - y) ≤ tsum (2 * n - 1) (2 * n - 1) :=
    Nat.le_trans (tsum_mono hm _) (Phase.tsum_mono_n _ hm)
  have hd := Phase.tsum_diag (2 * n - 1)
  have hsq : (2 * n - 1) * (2 * n - 1 + 1) = 4 * (n * n) - 2 * n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have : 2 * (k + 1) - 1 + 1 = 2 * (k + 1) := by omega
    rw [this]; grind
  rw [hsq] at hd
  have hp := pow_ineq_mp n hn7
  have hP1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  generalize tsum (x - y) (x - y) = K at hK ⊢
  generalize tsum (2 * n - 1) (2 * n - 1) = K' at hK hd
  generalize run (chain (s + 2 * H - 1) 2 n) N = R at hc ⊢
  generalize N - (s + 2 * H - 1) + 2 = l at hc hl
  generalize hP : 2 ^ n = P at hc hp hP1
  have h4 : (P - 1) * 3 ≤ (P - 1) * l := Nat.mul_le_mul_left _ hl
  have e4 : P * l = (P - 1) * l + l := by
    rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left l (show 0 < P by omega); omega
  have hnn : n ≤ n * n := Nat.le_mul_self n
  rw [e4] at hc
  generalize (P - 1) * l = Q at *
  generalize n * n = q at *
  omega

end MP

namespace MP

open Phase

/-- Cut-off trees of plane state `r` for a move `(x, y)`: rows `y, …` with first coordinate below `x`. -/
def tok (x y : Nat) : Option Nat → Nat
  | none => tsum (x - y) (x - y)
  | some r => tsum (x - y) (r + 1 - y)

/-- Option order with the full plane on top. -/
def oge : Option Nat → Option Nat → Bool
  | none, _ => true
  | some _, none => false
  | some a, some b => decide (b ≤ a)

def opts (t N : Nat) : List (Option Nat) := none :: (List.range ((N - t) / 2 + 1)).map some

def gainOK (x y N : Nat) (hi : List (Nat × Option Nat)) : Bool :=
  decide (N + 1 + (hi.map fun p => tok x y p.2).sum ≤ run (hi.flatMap fun p => drows p.1 y p.2 N) N)

/-- Full moved plane, short destroyed part: all cases with `y = 1`. -/
def caseBsmall : Bool :=
  (List.range 12).all fun w => (List.range (w + 1)).all fun A =>
    ((opts 3 (3 + w)).all fun r3 => (opts 2 (3 + w)).all fun r2 =>
      !(oge r2 r3) || gainOK (1 + A) 1 (3 + w) [(3, r3), (2, r2), (1, none)]) &&
    ((opts 3 (4 + w)).all fun r3 => gainOK (1 + A) 1 (4 + w) [(3, r3), (2, none)])

theorem caseBsmall_ok : caseBsmall = true := by native_decide

/-- Shifting a move by `c` rows. -/
def shr (c : Nat) : Option Nat → Option Nat
  | none => none
  | some r => some (r - c)

theorem drows_translate (t y c N : Nat) (r : Option Nat) (ht1 : 1 ≤ t) (hy : 1 ≤ y)
    (hN : t + 2 * c ≤ N) :
    drows t (y + c) r N = (drows t y (shr c r) (N - 2 * c)).map (· + 2 * c) := by
  unfold drows
  cases r with
  | none =>
    simp only [ht, shr]
    have e : (N - t) / 2 = (N - 2 * c - t) / 2 + c := by omega
    rw [e]
    generalize (N - 2 * c - t) / 2 = H
    rw [show t + 2 * (H + c) - 1 = (t + 2 * H - 1) + 2 * c by omega,
      show H + c + 1 - (y + c) = H + 1 - y by omega]
    exact chain_translate 2 (2 * c) _ _ (by
      have : (H + 1 - y - 1) * 2 ≤ 2 * H := by rw [Nat.sub_mul]; omega
      omega)
  | some r =>
    simp only [ht, shr]
    rcases Nat.lt_or_ge r c with hrc | hrc
    · rw [show r + 1 - (y + c) = 0 by omega, show r - c + 1 - y = 0 by omega]; rfl
    · rw [show t + 2 * r - 1 = (t + 2 * (r - c) - 1) + 2 * c by omega,
        show r + 1 - (y + c) = r - c + 1 - y by omega]
      exact chain_translate 2 (2 * c) _ _ (by
        have : (r - c + 1 - y - 1) * 2 ≤ 2 * (r - c) := by rw [Nat.sub_mul]; omega
        omega)

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} : ∀ L : List α, (∀ a ∈ L, f a = g a) →
    L.flatMap f = L.flatMap g
  | [], _ => rfl
  | a :: L, h => by
    simp only [List.flatMap_cons]
    rw [h a (by simp), flatMap_congr_mem L fun b hb => h b (by simp [hb])]

theorem tok_translate (x y c : Nat) (r : Option Nat) (hy : 1 ≤ y) :
    tok (x + c) (y + c) r = tok x y (shr c r) := by
  cases r with
  | none => simp only [tok, shr]; rw [show x + c - (y + c) = x - y by omega]
  | some r =>
    simp only [tok, shr]
    rw [show x + c - (y + c) = x - y by omega]
    rcases Nat.lt_or_ge r c with hrc | hrc
    · rw [show r + 1 - (y + c) = 0 by omega]
      rw [show r - c + 1 - y = 0 by omega]
    · rw [show r + 1 - (y + c) = r - c + 1 - y by omega]

theorem gain_translate (x y c N : Nat) (hy : 1 ≤ y) (hi : List (Nat × Option Nat))
    (ht1 : ∀ p ∈ hi, 1 ≤ p.1 ∧ p.1 + 2 * c ≤ N) :
    gainOK (x + c) (y + c) N hi = gainOK x y (N - 2 * c) (hi.map fun p => (p.1, shr c p.2)) := by
  unfold gainOK
  have hN : 2 * c ≤ N ∨ hi = [] := by
    cases hi with
    | nil => right; rfl
    | cons p _ => left; have := ht1 p (by simp); omega
  have e1 : (hi.map fun p => tok (x + c) (y + c) p.2).sum =
      ((hi.map fun p => (p.1, shr c p.2)).map fun p => tok x y p.2).sum := by
    simp only [List.map_map, Function.comp_def, tok_translate _ _ _ _ hy]
  have e2 : hi.flatMap (fun p => drows p.1 (y + c) p.2 N) =
      ((hi.map fun p => (p.1, shr c p.2)).flatMap fun p => drows p.1 y p.2 (N - 2 * c)).map (· + 2 * c) := by
    rw [List.flatMap_map, List.map_flatMap]
    exact flatMap_congr_mem hi fun p hp => drows_translate p.1 y c N p.2 (ht1 p hp).1 hy (ht1 p hp).2
  rw [e1, e2]
  rcases hN with hN | rfl
  · have := run_translate ((hi.map fun p => (p.1, shr c p.2)).flatMap fun p => drows p.1 y p.2 (N - 2 * c))
      (N - 2 * c) (2 * c)
    rw [show N - 2 * c + 2 * c = N by omega] at this
    rw [this]
    simp only [decide_eq_decide]
    omega
  · simp only [List.map_nil, List.sum_nil, List.flatMap_nil, run, decide_eq_decide]
    omega

end MP

namespace MP

open Phase

def hiP (s : Nat) (r1 r2 r3 : Option Nat) : List (Nat × Option Nat) :=
  match s with
  | 1 => [(3, r3), (2, r2), (1, r1)]
  | 2 => [(3, r3), (2, r2)]
  | _ => [(3, r3)]

/-- Strip invariant: a strip of plane `t` is playable at `N`. -/
def SOK (t N : Nat) : Option Nat → Prop
  | none => True
  | some r => t + 2 * r ≤ N

theorem drows_le {t y N : Nat} {r : Option Nat} (hy : 1 ≤ y) (h : SOK t N r) : ∀ b ∈ drows t y r N, b ≤ N := by
  intro b hb
  unfold drows at hb
  have hne : 0 < ht t r N + 1 - y := by
    rcases Nat.eq_zero_or_pos (ht t r N + 1 - y) with h0 | h0
    · rw [h0] at hb; simp [chain] at hb
    · exact h0
  have := (mem_chain hb).2
  cases r with
  | none => simp only [ht] at this hne; omega
  | some r => simp only [SOK] at h; simp only [ht] at this; omega

theorem length_drows (t y N : Nat) (r : Option Nat) : (drows t y r N).length = ht t r N + 1 - y := by
  unfold drows; exact length_chain _ _ _

/-- The moved plane pays for itself plus one. -/
theorem plast (s x y N : Nat) (r : Option Nat) (hy : 1 ≤ y) (hxy : y ≤ x) (hlegal : s + x + y ≤ N)
    (hok : SOK s N r) (hal : match r with | none => True | some r => y ≤ r) :
    N + 1 + tok x y r ≤ run (drows s y r N) N := by
  cases r with
  | none =>
    have h := Phase.tri_full_move s x y N hy hxy hlegal
    unfold drows; simp only [ht, tok]
    rwa [show (N - s) / 2 + 1 - y = (N - s) / 2 - y + 1 by omega]
  | some r =>
    simp only [SOK] at hok
    simp only at hal
    have h := tri_strip_move s r x y N hy hal hxy hlegal (by omega)
    unfold drows; simp only [ht, tok]
    rwa [show r + 1 - y = r - y + 1 by omega]

theorem run_last_ge (A B : List Nat) (N : Nat) : run B N ≤ run (A ++ B) N := by
  rw [run_append]; exact run_mono B (le_run A N)

theorem tok_le (x y : Nat) (r : Option Nat) : tok x y r ≤ tsum (x - y) (x - y) := by
  cases r with
  | none => exact Nat.le_refl _
  | some r => exact tsum_le_diag _ _

/-- Strip higher plane under a strip moved plane. -/
theorem hi_pay (s t x y N k : Nat) (r : Option Nat) (hy : 1 ≤ y) (hxy : y ≤ x) (hlegal : s + x + y ≤ N)
    (hts : t ≤ s + 2) (hok : SOK t N r) (hs : r ≠ none) (hk : ht t r N + 1 - y ≤ k) :
    tok x y r ≤ 2 ^ k * (run (drows t y r N) N - N) := by
  cases r with
  | none => exact absurd rfl hs
  | some r =>
    simp only [SOK] at hok
    simp only [ht] at hk
    exact hi_strip_pay s t r x y N k hy hxy hlegal hts hok hk

theorem oge_some {a : Nat} {r : Option Nat} (h : oge (some a) r = true) : ∃ b, r = some b ∧ b ≤ a := by
  cases r with
  | none => simp [oge] at h
  | some b => exact ⟨b, rfl, by simpa [oge] using h⟩

/-- Two blocks, the second played last. -/
theorem two_blocks (A B : List Nat) (N : Nat) (hB : ∀ o ∈ B, o ≤ N) :
    run (A ++ B) N - N = (run B N - N) + 2 ^ B.length * (run A N - N) := by
  rw [gain_append_exact A B N hB]
  have := le_run B N
  omega

theorem mi_A (s x y N : Nat) (r1 r2 r3 : Option Nat) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (hy : 1 ≤ y) (hxy : y ≤ x)
    (hlegal : s + x + y ≤ N) (h1 : SOK 1 N r1) (h2 : SOK 2 N r2) (h3 : SOK 3 N r3)
    (ho12 : oge r1 r2 = true) (ho23 : oge r2 r3 = true) (rs : Nat)
    (hrs : (hiP s r1 r2 r3).getLast? = some (s, some rs)) (hal : y ≤ rs) :
    gainOK x y N (hiP s r1 r2 r3) = true := by
  unfold gainOK
  simp only [decide_eq_true_eq]
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl
  · -- planes 3, 2, 1
    simp only [hiP, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq,
      Prod.mk.injEq, true_and] at hrs
    subst hrs
    obtain ⟨b2, rfl, hb2⟩ := oge_some ho12
    obtain ⟨b3, rfl, hb3⟩ := oge_some ho23
    simp only [hiP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, ← List.append_assoc]
    have hp1 := plast 1 x y N (some rs) hy hxy hlegal h1 hal
    have hq2 := hi_pay 1 2 x y N (rs + 1 - y) (some b2) hy hxy hlegal (by omega) h2 (by simp)
      (by simp only [ht]; omega)
    have hq3 := hi_pay 1 3 x y N (rs + 1 - y + (b2 + 1 - y)) (some b3) hy hxy hlegal (by omega) h3 (by simp)
      (by simp only [ht]; omega)
    have g1 := two_blocks (drows 3 y (some b3) N ++ drows 2 y (some b2) N) (drows 1 y (some rs) N) N
      (drows_le hy h1)
    have g2 := two_blocks (drows 3 y (some b3) N) (drows 2 y (some b2) N) N (drows_le hy h2)
    rw [length_drows] at g1 g2
    simp only [ht] at g1 g2
    rw [Nat.pow_add] at hq3
    have hr := le_run (drows 1 y (some rs) N ++ []) N
    have := le_run (drows 3 y (some b3) N ++ drows 2 y (some b2) N ++ drows 1 y (some rs) N) N
    generalize run (drows 3 y (some b3) N ++ drows 2 y (some b2) N ++ drows 1 y (some rs) N) N = R at g1 this ⊢
    generalize run (drows 3 y (some b3) N ++ drows 2 y (some b2) N) N - N = G23 at g1 g2
    generalize run (drows 1 y (some rs) N) N = R1 at g1 hp1
    generalize run (drows 2 y (some b2) N) N - N = G2 at g2 hq2
    generalize run (drows 3 y (some b3) N) N - N = G3 at g2 hq3
    generalize 2 ^ (rs + 1 - y) = P1 at g1 hq2 hq3
    generalize 2 ^ (b2 + 1 - y) = P2 at g2 hq3
    rw [g2, Nat.mul_add] at g1
    rw [Nat.mul_assoc] at hq3
    have := le_run (drows 1 y (some rs) N) N
    omega
  · simp only [hiP, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq,
      Prod.mk.injEq, true_and] at hrs
    subst hrs
    obtain ⟨b3, rfl, hb3⟩ := oge_some ho23
    simp only [hiP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    have hp2 := plast 2 x y N (some rs) hy hxy hlegal h2 hal
    have hq3 := hi_pay 2 3 x y N (rs + 1 - y) (some b3) hy hxy hlegal (by omega) h3 (by simp)
      (by simp only [ht]; omega)
    have g := two_blocks (drows 3 y (some b3) N) (drows 2 y (some rs) N) N (drows_le hy h2)
    rw [length_drows] at g
    simp only [ht] at g
    have := le_run (drows 2 y (some rs) N) N
    generalize run (drows 3 y (some b3) N ++ drows 2 y (some rs) N) N = R at g ⊢
    generalize run (drows 2 y (some rs) N) N = R2 at g hp2 this
    generalize run (drows 3 y (some b3) N) N - N = G3 at g hq3
    generalize 2 ^ (rs + 1 - y) = P at g hq3
    omega
  · simp only [hiP, List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq, true_and] at hrs
    subst hrs
    simp only [hiP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    have := plast 3 x y N (some rs) hy hxy hlegal h3 hal
    omega

end MP

namespace MP

open Phase

theorem shr_opts {t N c : Nat} {r : Option Nat} (h : SOK t N r) : shr c r ∈ opts t (N - 2 * c) := by
  cases r with
  | none => simp [shr, opts]
  | some r =>
    simp only [SOK] at h
    simp only [shr, opts, List.mem_cons, List.mem_map, List.mem_range, reduceCtorEq, false_or]
    exact ⟨r - c, by omega, rfl⟩

theorem oge_shr {c : Nat} {a b : Option Nat} (h : oge a b = true) : oge (shr c a) (shr c b) = true := by
  cases a with
  | none => simp [shr, oge]
  | some a => cases b with
    | none => simp [oge] at h
    | some b => simp only [shr, oge, decide_eq_true_eq] at h ⊢; omega

theorem mi_B (s x y N : Nat) (r1 r2 r3 : Option Nat) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (hy : 1 ≤ y)
    (hxy : y ≤ x) (hlegal : s + x + y ≤ N) (h1 : SOK 1 N r1) (h2 : SOK 2 N r2) (h3 : SOK 3 N r3)
    (ho23 : oge r2 r3 = true) (hrs : (hiP s r1 r2 r3).getLast? = some (s, none)) :
    gainOK x y N (hiP s r1 r2 r3) = true := by
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl
  rotate_right
  · simp only [hiP, List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq, true_and] at hrs
    subst hrs
    unfold gainOK
    simp only [hiP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, decide_eq_true_eq]
    have := plast 3 x y N none hy hxy hlegal trivial trivial
    omega
  all_goals
    simp only [hiP, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq,
      Prod.mk.injEq, true_and] at hrs
    subst hrs
  · by_cases hbig : 12 ≤ N - 1 - 2 * y
    · unfold gainOK
      simp only [hiP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, ← List.append_assoc, decide_eq_true_eq]
      have hb := full_big_pay 1 x y N hy hxy hlegal hbig
      have := run_last_ge (drows 3 y r3 N ++ drows 2 y r2 N) (drows 1 y none N) N
      have t2 := tok_le x y r2
      have t3 := tok_le x y r3
      have e : tok x y none = tsum (x - y) (x - y) := rfl
      rw [e]
      omega
    · -- translate to y = 1 and use the finite check
      have hc := gain_translate (x - (y - 1)) 1 (y - 1) N (by decide) (hiP 1 none r2 r3) (by
        intro p hp; simp only [hiP, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> simp <;> omega)
      rw [show x - (y - 1) + (y - 1) = x by omega, show 1 + (y - 1) = y by omega] at hc
      rw [hc]
      have hck := caseBsmall_ok
      unfold caseBsmall at hck
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at hck
      have hw : N - 2 * (y - 1) - 3 < 12 := by omega
      obtain ⟨hA, -⟩ := hck (N - 2 * (y - 1) - 3) hw (x - y) (by omega)
      have := hA (shr (y - 1) r3) (by rw [show 3 + (N - 2 * (y - 1) - 3) = N - 2 * (y - 1) by omega]; exact shr_opts h3)
        (shr (y - 1) r2) (by rw [show 3 + (N - 2 * (y - 1) - 3) = N - 2 * (y - 1) by omega]; exact shr_opts h2)
      rw [show 3 + (N - 2 * (y - 1) - 3) = N - 2 * (y - 1) by omega,
        show 1 + (x - y) = x - (y - 1) by omega] at this
      rcases this with h | h
      · rw [oge_shr ho23] at h; exact absurd h (by decide)
      · simpa [hiP, shr] using h
  · by_cases hbig : 12 ≤ N - 2 - 2 * y
    · unfold gainOK
      simp only [hiP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, decide_eq_true_eq]
      have hb := full_big_pay 2 x y N hy hxy hlegal hbig
      have := run_last_ge (drows 3 y r3 N) (drows 2 y none N) N
      have t3 := tok_le x y r3
      have e : tok x y none = tsum (x - y) (x - y) := rfl
      rw [e]
      omega
    · have hc := gain_translate (x - (y - 1)) 1 (y - 1) N (by decide) (hiP 2 r1 none r3) (by
        intro p hp; simp only [hiP, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl <;> simp <;> omega)
      rw [show x - (y - 1) + (y - 1) = x by omega, show 1 + (y - 1) = y by omega] at hc
      rw [hc]
      have hck := caseBsmall_ok
      unfold caseBsmall at hck
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at hck
      have hw : N - 2 * (y - 1) - 4 < 12 := by omega
      obtain ⟨-, hB⟩ := hck (N - 2 * (y - 1) - 4) hw (x - y) (by omega)
      have := hB (shr (y - 1) r3) (by rw [show 4 + (N - 2 * (y - 1) - 4) = N - 2 * (y - 1) by omega]; exact shr_opts h3)
      rw [show 4 + (N - 2 * (y - 1) - 4) = N - 2 * (y - 1) by omega,
        show 1 + (x - y) = x - (y - 1) by omega] at this
      simpa [hiP, shr] using this

end MP
