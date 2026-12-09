import TreeCert.MultiPlane
import TreeCert.PathSkel

/-!
# The plane game: up to three planes, an optional ray, the paths

A model provides planes `1, …, np` (points `(k, a, b)`, `a ≥ b ≥ 1`, size `k + a + b`, ordered across
planes), optionally a ray at index `np + 1` (offset 2), and the paths at index 0. The relaxed state
keeps each plane as a strip or full, the ray and paths flags and a token list; the potential plays the
ray first, then planes `3, 2, 1`, then doubles for the paths.
-/

open Tree Phase MP

/-- Points `(t, a, b)` with `y ≤ b < y + n` and `b ≤ a < X`. -/
def tokRows (t X y n : Nat) : List Pt :=
  (List.range n).flatMap fun j => (List.range (X - y - j)).map fun i => (t, y + j + i, y + j)

theorem mem_tokRows {t X y n t' a b : Nat} :
    (t', a, b) ∈ tokRows t X y n ↔ t' = t ∧ y ≤ b ∧ b < y + n ∧ b ≤ a ∧ a < X := by
  unfold tokRows
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, i, hi, rfl, rfl, rfl⟩; omega
  · rintro ⟨rfl, h1, h2, h3, h4⟩; exact ⟨b - y, by omega, a - b, by omega, rfl, by omega, by omega⟩

theorem length_tokRows (t X y : Nat) : ∀ n, (tokRows t X y n).length = tsum (X - y) n
  | 0 => rfl
  | n + 1 => by
    unfold tokRows at *
    rw [List.range_succ, List.flatMap_append]
    simp only [List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
      List.length_range, tsum]
    rw [← length_tokRows t X y n]
    unfold tokRows
    omega


/-! ## Path moves -/

theorem gain_rows_mono (t : Nat) (r : Option Nat) {Z Z' : Nat} (h : Z ≤ Z') :
    run (rows t r Z) Z - Z ≤ run (rows t r Z') Z' - Z' := by
  obtain ⟨D, hD⟩ := rows_grows t r h
  rw [hD]
  have := run_append_gain D (rows t r Z) Z'
  have := gain_mono (rows t r Z) h
  unfold gain at *
  omega

theorem fin3_gain (r1 r2 r3 : Option Nat) (N : Nat) :
    (run (rows 3 r3 N) N - N) + (run (rows 2 r2 N) N - N) + (run (rows 1 r1 N) N - N) ≤
      fin [(3, r3), (2, r2), (1, r1)] N - N := by
  simp only [fin]
  generalize hZ1 : run (rows 3 r3 N) N = Z1
  generalize hZ2 : run (rows 2 r2 Z1) Z1 = Z2
  have h1 : N ≤ Z1 := hZ1 ▸ le_run _ N
  have h2 : Z1 ≤ Z2 := hZ2 ▸ le_run _ Z1
  have g2 := gain_rows_mono 2 r2 h1
  have g1 := gain_rows_mono 1 r1 (Nat.le_trans h1 h2)
  have := le_run (rows 1 r1 Z2) Z2
  rw [hZ2] at g2
  omega

theorem full_surv5 {N v : Nat} (hN : 5 ≤ N) (hv : v ≤ N) :
    tsum (v - 2) (v - 2) ≤ 2 * gain (triRows 1 N) N := by
  rcases (by omega : N = 5 ∨ N = 6 ∨ 7 ≤ N) with rfl | rfl | h7
  · revert v; decide
  · revert v; decide
  · exact full_surv (by decide) h7 hv

def nP (X : Nat) : Option Nat → Nat
  | none => X - 1
  | some r => r

/-- Plane `t`'s trees left by a path with `v` vertices are paid twice by its rows. -/
theorem surv_plane (t v N : Nat) (r : Option Nat) (ht1 : 1 ≤ t) (hN : t + 4 ≤ N) (hv : v ≤ N)
    (hok : SOK t N r) : tsum (v - t - 1) (nP (v - t) r) ≤ 2 * (run (rows t r N) N - N) := by
  have hNc : N = (N - (t - 1)) + (t - 1) := by omega
  cases r with
  | none =>
    have e : rows t none N = (triRows 1 (N - (t - 1))).map (· + (t - 1)) := by
      unfold rows triRows; simp only [ht]
      rw [show (N - (t - 1) - 1) / 2 = (N - t) / 2 by omega]
      rw [← chain_translate 2 (t - 1) _ _ (by
        have : ((N - t) / 2 - 1) * 2 ≤ 2 * ((N - t) / 2) := by rw [Nat.sub_mul]; omega
        omega)]
      congr 1; omega
    rw [e]
    have hs := full_surv5 (N := N - (t - 1)) (v := v - (t - 1)) (by omega) (by omega)
    have tr := run_translate (triRows 1 (N - (t - 1))) (N - (t - 1)) (t - 1)
    rw [← hNc] at tr
    rw [tr]
    unfold gain at hs
    simp only [nP]
    rw [show v - t - 1 = v - (t - 1) - 2 by omega]
    omega
  | some r =>
    simp only [SOK] at hok
    have e : rows t (some r) N = (chain (1 + 2 * r - 1) 2 r).map (· + (t - 1)) := by
      unfold rows; simp only [ht]
      rw [← chain_translate 2 (t - 1) _ _ (by
        have : (r - 1) * 2 ≤ 2 * r := by rw [Nat.sub_mul]; omega
        omega)]
      congr 1; omega
    rw [e]
    have hs := strip_surv (o := 1) (r := r) (N := N - (t - 1)) (v := v - (t - 1)) (by decide)
      (by omega) (by omega)
    have tr := run_translate (chain (1 + 2 * r - 1) 2 r) (N - (t - 1)) (t - 1)
    rw [← hNc] at tr
    rw [tr]
    unfold gain at hs
    simp only [nP]
    rw [show v - t - 1 = v - (t - 1) - 2 by omega]
    omega


/-! ## Models of the plane game -/

/-- What the plane game needs from a model of an opening. -/
structure PM (o : List Tree) where
  m : Model o
  np : Nat
  hnp : np = 2 ∨ np = 3
  ray : Bool
  /-- a path kills plane 3 only from `d3` more vertices on (`d3 ≤ 1`) -/
  d3 : Nat
  hd3 : d3 ≤ 1 ∧ (d3 = 1 → np = 3)
  info : ∀ t, Alive o t →
    ((m.pt t).1 = 0 ∧ 1 ≤ (m.pt t).2.1 ∧ t.size = (m.pt t).2.1 ∧ (m.pt t).2.2 = 0) ∨
    (1 ≤ (m.pt t).1 ∧ (m.pt t).1 ≤ np ∧ 1 ≤ (m.pt t).2.2 ∧ (m.pt t).2.2 ≤ (m.pt t).2.1 ∧
      t.size = (m.pt t).1 + (m.pt t).2.1 + (m.pt t).2.2) ∨
    (ray = true ∧ (m.pt t).1 = np + 1 ∧ 1 ≤ (m.pt t).2.1 ∧ (m.pt t).2.2 = 0 ∧ t.size = 2 + (m.pt t).2.1)
  cross : ∀ t t', Alive o t → Alive o t' → 1 ≤ (m.pt t).1 → (m.pt t).1 ≤ (m.pt t').1 → (m.pt t').1 ≤ np →
    (m.pt t).2.1 ≤ (m.pt t').2.1 → (m.pt t).2.2 ≤ (m.pt t').2.2 → Emb t t'
  pkill : ∀ t t', Alive o t → Alive o t' → (m.pt t).1 = 0 → 1 ≤ (m.pt t').1 → (m.pt t').1 ≤ np →
    (m.pt t).2.1 + (if (m.pt t').1 = 3 then d3 else 0) ≤ (m.pt t').1 + (m.pt t').2.1 → Emb t t'
  ppath : ∀ t t', Alive o t → Alive o t' → (m.pt t).1 = 0 → (m.pt t').1 = 0 →
    (m.pt t).2.1 ≤ (m.pt t').2.1 → Emb t t'
  rkill : ∀ t t', Alive o t → Alive o t' → (m.pt t).1 = 0 → (m.pt t').1 = np + 1 →
    (m.pt t).2.1 ≤ (m.pt t').2.1 + 1 → Emb t t'
  rord : ∀ t t', Alive o t → Alive o t' → (m.pt t).1 = np + 1 → (m.pt t').1 = np + 1 →
    (m.pt t).2.1 ≤ (m.pt t').2.1 → Emb t t'

/-! ## The relaxed game -/

structure MS where
  r1 : Option Nat
  r2 : Option Nat
  r3 : Option Nat
  paths : Bool
  ray : Bool
  extra : List Pt

namespace MS

def rr (s : MS) : Nat → Option Nat
  | 1 => s.r1
  | 2 => s.r2
  | _ => s.r3

def pl (s : MS) : List (Nat × Option Nat) := [(3, s.r3), (2, s.r2), (1, s.r1)]

def rph (s : MS) : List Nat := if s.ray then [2] else []

def F (s : MS) (N : Nat) : Nat := (if s.paths then 2 else 1) * fin s.pl (run s.rph N)

def phi (s : MS) (M : Nat) : Nat := s.F (M + s.extra.length) - M

def alive (r : Option Nat) (b : Nat) : Prop :=
  match r with
  | none => True
  | some r => b ≤ r

def Live (np : Nat) (s : MS) (p : Pt) : Prop :=
  p ∈ s.extra ∨ (s.paths = true ∧ p.1 = 0) ∨ (1 ≤ p.1 ∧ p.1 ≤ np ∧ alive (s.rr p.1) p.2.2) ∨
    (s.ray = true ∧ p.1 = np + 1)

def Ok (np : Nat) (s : MS) (N : Nat) : Prop :=
  SOK 1 N s.r1 ∧ SOK 2 N s.r2 ∧ SOK 3 N s.r3 ∧ oge s.r1 s.r2 = true ∧ oge s.r2 s.r3 = true ∧
    (np = 2 → s.r3 = some 0)

theorem le_F (s : MS) (N : Nat) : N ≤ s.F N := by
  unfold F
  have := le_fin s.pl (run s.rph N)
  have := le_run s.rph N
  split <;> omega

end MS

def RelP {o : List Tree} (pm : PM o) (A : Tree → Prop) (s : MS) : Prop :=
  (∀ t, A t → Alive o t) ∧ ∀ t, A t → MS.Live pm.np s (pm.m.pt t)

theorem ptle_refl (f : FSpec) (p : Pt) : PtLe f p p := by
  unfold PtLe; split <;> simp

theorem SOK.mono {t N N' : Nat} {r : Option Nat} (h : SOK t N r) (hN : N ≤ N') : SOK t N' r := by
  cases r with
  | none => trivial
  | some r => simp only [SOK] at h ⊢; omega

variable {o : List Tree}

theorem step_tok (pm : PM o) (A : Tree → Prop) (s : MS) (M : Nat) (hok : s.Ok pm.np (M + s.extra.length))
    (hrel : RelP pm A s) (t : Tree) (ht : A t) (hx : pm.m.pt t ∈ s.extra) :
    ∃ s' : MS, s'.Ok pm.np (M + 1 + s'.extra.length) ∧ RelP pm (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hlen := List.length_erase_of_mem hx
  have hpos : 0 < s.extra.length := List.length_pos_of_mem hx
  have eN : M + 1 + (s.extra.erase (pm.m.pt t)).length = M + s.extra.length := by omega
  refine ⟨{ s with extra := s.extra.erase (pm.m.pt t) }, ?_, ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · show MS.Ok _ _ (M + 1 + (s.extra.erase (pm.m.pt t)).length)
    rw [eN]; exact hok
  · rcases hrel.2 t' h with hx' | hp | hpl | hry
    · left
      show pm.m.pt t' ∈ s.extra.erase (pm.m.pt t)
      by_cases he : pm.m.pt t' = pm.m.pt t
      · exact absurd (pm.m.ord t t' (hrel.1 t ht) (hrel.1 t' h) (by rw [he]) (by rw [he]; exact ptle_refl _ _)) hne
      · exact (List.mem_erase_of_ne he).mpr hx'
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hpl))
    · exact Or.inr (Or.inr (Or.inr hry))
  · show MS.F _ (M + 1 + (s.extra.erase (pm.m.pt t)).length) - (M + 1) + 1 ≤ MS.F s (M + s.extra.length) - M
    rw [eN]
    have : MS.F { s with extra := s.extra.erase (pm.m.pt t) } = s.F := rfl
    rw [this]
    have := s.le_F (M + s.extra.length)
    omega

/-- A ray move: the smaller ray trees become tokens, paid by the ray's phase. -/
theorem step_ray (pm : PM o) (A : Tree → Prop) (s : MS) (M : Nat) (hok : s.Ok pm.np (M + s.extra.length))
    (hrel : RelP pm A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (hr : s.ray = true)
    (hk : (pm.m.pt t).1 = pm.np + 1) :
    ∃ s' : MS, s'.Ok pm.np (M + 1 + s'.extra.length) ∧ RelP pm (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  have hnp := pm.hnp
  obtain ⟨-, -, ha1, -, hts⟩ : pm.ray = true ∧ (pm.m.pt t).1 = pm.np + 1 ∧ 1 ≤ (pm.m.pt t).2.1 ∧
      (pm.m.pt t).2.2 = 0 ∧ t.size = 2 + (pm.m.pt t).2.1 := by
    rcases pm.info t hto with h | h | h
    · omega
    · omega
    · exact h
  generalize ha : (pm.m.pt t).2.1 = a at ha1 hts
  refine ⟨{ s with ray := false, extra := s.extra ++ cutRay (pm.np + 1) a }, ?_,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hok
    have hle : M + s.extra.length ≤ M + 1 + (s.extra ++ cutRay (pm.np + 1) a).length := by
      simp only [List.length_append]; omega
    exact ⟨SOK.mono h1 hle, SOK.mono h2 hle, SOK.mono h3 hle, h4, h5, h6⟩
  · have ht' := hrel.1 t' h
    rcases hrel.2 t' h with hx' | hp | hpl | ⟨-, hk'⟩
    · exact Or.inl (List.mem_append_left _ hx')
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hpl))
    · refine Or.inl (List.mem_append_right _ ?_)
      have hlt : (pm.m.pt t').2.1 < a := Classical.byContradiction fun hc =>
        hne (pm.rord t t' hto ht' hk hk' (by omega))
      obtain ⟨-, -, ha1', hb0', -⟩ : pm.ray = true ∧ (pm.m.pt t').1 = pm.np + 1 ∧ 1 ≤ (pm.m.pt t').2.1 ∧
          (pm.m.pt t').2.2 = 0 ∧ t'.size = 2 + (pm.m.pt t').2.1 := by
        rcases pm.info t' ht' with h | h | h
        · omega
        · omega
        · exact h
      rcases e : pm.m.pt t' with ⟨i', a', b'⟩
      rw [e] at hk' ha1' hb0' hlt
      exact mem_cutRay.mpr ⟨hk', ha1', hlt, hb0'⟩
  · show MS.F _ (M + 1 + (s.extra ++ cutRay (pm.np + 1) a).length) - (M + 1) + 1 ≤ MS.F s (M + s.extra.length) - M
    simp only [List.length_append, length_cutRay]
    have e1 : M + 1 + (s.extra.length + (a - 1)) = M + s.extra.length + a := by omega
    rw [e1]
    unfold MS.F MS.rph
    have hpl : MS.pl { s with ray := false, extra := s.extra ++ cutRay (pm.np + 1) a } = s.pl := rfl
    rw [hpl]
    simp only [hr, ite_true, Bool.false_eq_true, ite_false]
    have hmono := fin_mono s.pl (show M + s.extra.length + a ≤ run [2] (M + s.extra.length) by
      show _ ≤ (M + s.extra.length) + ((M + s.extra.length) - 2); omega)
    have := le_fin s.pl (M + s.extra.length + a)
    simp only [run] at hmono ⊢
    split <;> omega

theorem tsum_succ_le (m : Nat) : ∀ n, tsum (m + 1) n ≤ tsum m n + n
  | 0 => Nat.le_refl _
  | n + 1 => by simp only [tsum]; have := tsum_succ_le m n; omega

theorem run_ge_len : ∀ (L : List Nat) (Z : Nat), (∀ o ∈ L, o < Z) → Z + L.length ≤ run L Z
  | [], Z, _ => by simp [run]
  | o :: L, Z, h => by
    have ho := h o (by simp)
    show Z + (L.length + 1) ≤ run L (g o Z)
    have := run_ge_len L (g o Z) (fun o' h' => Nat.lt_of_lt_of_le (h o' (by simp [h'])) (le_g o Z))
    unfold g at *
    have := run_mono L (show Z + 1 ≤ Z + (Z - o) by omega)
    omega

theorem gain_ge_ht (t N : Nat) (r : Option Nat) (ht1 : 1 ≤ t) (h : SOK t N r) :
    ht t r N ≤ run (rows t r N) N - N := by
  have := run_ge_len (rows t r N) N (fun o ho => by
    unfold rows at ho
    have hm := mem_chain ho
    have hne : 0 < ht t r N := by
      rcases Nat.eq_zero_or_pos (ht t r N) with h0 | h0
      · rw [h0] at ho; simp [chain] at ho
      · exact h0
    cases r with
    | none => simp only [ht] at hm hne ⊢; omega
    | some r => simp only [SOK] at h; simp only [ht] at hm; omega)
  unfold rows at this
  rw [length_chain] at this
  unfold rows
  omega

theorem pow_three_ge : ∀ H : Nat, 2 ≤ H → 4 * H + 4 ≤ 3 * 2 ^ H
  | 0, h | 1, h => absurd h (by decide)
  | 2, _ => by decide
  | H + 3, _ => by
    have := pow_three_ge (H + 2) (by omega)
    rw [Nat.pow_succ]; omega

theorem gain_full_ge (t N : Nat) (h : t + 4 ≤ N) : N - t ≤ run (rows t none N) N - N := by
  unfold rows; simp only [ht]
  generalize hH : (N - t) / 2 = H
  have hH2 : 2 ≤ H := by omega
  have hc := run_chain 2 H (t + 2 * H - 1) N (by omega) (by
    have : (H - 1) * 2 = 2 * H - 2 := by rw [Nat.sub_mul]; omega
    omega)
  have hp := pow_three_ge H hH2
  have hl : N - (t + 2 * H - 1) + 2 ≥ 3 := by omega
  generalize run (chain (t + 2 * H - 1) 2 H) N = R at hc ⊢
  generalize N - (t + 2 * H - 1) + 2 = l at hc hl
  generalize hP : 2 ^ H = P at hc hp
  have h4 : (P - 1) * 3 ≤ (P - 1) * l := Nat.mul_le_mul_left _ hl
  have e4 : P * l = (P - 1) * l + l := by
    rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left l (show 0 < P by omega); omega
  rw [e4] at hc
  generalize (P - 1) * l = Q at *
  omega

/-- The extra diagonal a path leaves in plane 3 when `d3 = 1` costs at most plane 3's gain. -/
theorem surv3 (d3 v N : Nat) (r : Option Nat) (hd : d3 ≤ 1) (hN : 7 ≤ N) (hv : v ≤ N) (hok : SOK 3 N r) :
    tsum (v - 3 + d3 - 1) (nP (v - 3 + d3) r) ≤
      tsum (v - 3 - 1) (nP (v - 3) r) + d3 * (run (rows 3 r N) N - N) := by
  rcases (by omega : d3 = 0 ∨ d3 = 1) with rfl | rfl
  · simp
  rw [Nat.one_mul]
  cases r with
  | none =>
    have hg := gain_full_ge 3 N (by omega)
    simp only [nP]
    rcases (by omega : v ≤ 3 ∨ 4 ≤ v) with hv3 | hv4
    · rw [show v - 3 + 1 - 1 = 0 by omega]; simp [tsum]
    · obtain ⟨m, rfl⟩ : ∃ m, v = m + 4 := ⟨v - 4, by omega⟩
      rw [show m + 4 - 3 + 1 - 1 = m + 1 by omega, show m + 4 - 3 - 1 = m by omega]
      have h1 := tsum_succ_le m m
      show tsum (m + 1) m + (m + 1 - m) ≤ tsum m m + (run (rows 3 none N) N - N)
      omega
  | some r =>
    have hg := gain_ge_ht 3 N (some r) (by decide) hok
    simp only [nP, ht] at hg ⊢
    rcases (by omega : v ≤ 3 ∨ 4 ≤ v) with hv3 | hv4
    · rw [show v - 3 + 1 - 1 = v - 3 - 1 by omega]; omega
    · rw [show v - 3 + 1 - 1 = (v - 3 - 1) + 1 by omega]
      have := tsum_succ_le (v - 3 - 1) r
      omega

/-- Plane 2's rows double plane 3's gain. -/
theorem fin3_gain2 (r1 r2 r3 : Option Nat) (Z : Nat) (hZ : 7 ≤ Z) (h2 : SOK 2 Z r2) (h3 : SOK 3 Z r3)
    (ho : oge r2 r3 = true) :
    (run (rows 3 r3 Z) Z - Z) * 2 + (run (rows 2 r2 Z) Z - Z) + (run (rows 1 r1 Z) Z - Z) ≤
      fin [(3, r3), (2, r2), (1, r1)] Z - Z := by
  simp only [fin]
  generalize hZ1 : run (rows 3 r3 Z) Z = Z1
  generalize hZ2 : run (rows 2 r2 Z1) Z1 = Z2
  have h1 : Z ≤ Z1 := hZ1 ▸ le_run _ Z
  have hZ2' : Z1 ≤ Z2 := hZ2 ▸ le_run _ Z1
  have g1 := gain_rows_mono 1 r1 (Nat.le_trans h1 hZ2')
  have := le_run (rows 1 r1 Z2) Z2
  -- plane 2 at Z1 ≥ plane 2 at Z plus (Z1 - Z), unless plane 3 is empty
  have key : (run (rows 2 r2 Z) Z - Z) + (Z1 - Z) ≤ Z2 - Z1 ∨ Z1 = Z := by
    by_cases hr2 : r2 = some 0
    · right
      subst hr2
      have : r3 = some 0 := by
        cases r3 with
        | none => simp [oge] at ho
        | some b => simp only [oge, decide_eq_true_eq] at ho; rw [show b = 0 by omega]
      subst this
      rw [← hZ1]; rfl
    · left
      obtain ⟨D, hD⟩ := rows_grows 2 r2 h1
      rw [← hZ2, hD, run_append]
      have hne : 1 ≤ (rows 2 r2 Z).length := by
        unfold rows; rw [length_chain]
        cases r2 with
        | none => simp only [ht]; omega
        | some b =>
          simp only [ht]
          rcases Nat.eq_zero_or_pos b with h0 | hb
          · exact absurd (by rw [h0]) hr2
          · omega
      have hpl : ∀ o ∈ rows 2 r2 Z, o ≤ Z := fun o ho => by
        unfold rows at ho
        have := (mem_chain ho).2
        cases r2 with
        | none => simp only [ht] at this; omega
        | some b => simp only [SOK] at h2; simp only [ht] at this; omega
      have hs := run_shift (rows 2 r2 Z) Z (Z1 - Z) hpl
      rw [show Z + (Z1 - Z) = Z1 by omega] at hs
      have hP : 2 ≤ 2 ^ (rows 2 r2 Z).length := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) hne; simpa using this
      have hm := run_mono (rows 2 r2 Z) (le_run D Z1)
      have hge := le_run (rows 2 r2 Z) Z
      have : 2 * (Z1 - Z) ≤ 2 ^ (rows 2 r2 Z).length * (Z1 - Z) := Nat.mul_le_mul_right _ hP
      omega
  rw [hZ1] at *
  rcases key with k | k
  · omega
  · have g2 := gain_rows_mono 2 r2 h1
    rw [hZ2] at g2
    omega

def survAll (d3 : Nat) (s : MS) (v : Nat) : List Pt :=
  tokRows 3 (v - 3 + d3) 1 (nP (v - 3 + d3) s.r3) ++ tokRows 2 (v - 2) 1 (nP (v - 2) s.r2) ++
    tokRows 1 (v - 1) 1 (nP (v - 1) s.r1)

theorem mem_survAll (d3 : Nat) (s : MS) (v k a b : Nat) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hb1 : 1 ≤ b)
    (hba : b ≤ a) (hav : a + k < v + (if k = 3 then d3 else 0)) (hal : MS.alive (s.rr k) b) :
    (k, a, b) ∈ survAll d3 s v := by
  have key : ∀ (X : Nat) (r : Option Nat), a < X → MS.alive r b → (k, a, b) ∈ tokRows k X 1 (nP X r) := by
    intro X r hX hr
    rw [mem_tokRows]
    cases r with
    | none => simp only [nP]; exact ⟨trivial, by omega, by omega, by omega, by omega⟩
    | some r => simp only [nP]; simp only [MS.alive] at hr; exact ⟨trivial, by omega, by omega, by omega, by omega⟩
  unfold survAll
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · exact List.mem_append_right _ (key _ _ (by simp at hav; omega) hal)
  · exact List.mem_append_left _ (List.mem_append_right _ (key _ _ (by simp at hav; omega) hal))
  · exact List.mem_append_left _ (List.mem_append_left _ (key _ _ (by simp at hav; omega) hal))

theorem length_survAll (d3 : Nat) (s : MS) (v : Nat) : (survAll d3 s v).length =
    tsum (v - 3 + d3 - 1) (nP (v - 3 + d3) s.r3) + tsum (v - 2 - 1) (nP (v - 2) s.r2) +
      tsum (v - 1 - 1) (nP (v - 1) s.r1) := by
  simp [survAll, length_tokRows]; omega

theorem fin_zero (N : Nat) : fin [(3, some 0), (2, some 0), (1, some 0)] N = N := rfl

def raySurv (np : Nat) (s : MS) (v : Nat) : List Pt := if s.ray then cutRay (np + 1) (v - 1) else []

theorem step_path (pm : PM o) (A : Tree → Prop) (s : MS) (M : Nat) (hM : 7 ≤ M)
    (hok : s.Ok pm.np (M + s.extra.length)) (hrel : RelP pm A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M)
    (hp : s.paths = true) (h0 : (pm.m.pt t).1 = 0) :
    ∃ s' : MS, s'.Ok pm.np (M + 1 + s'.extra.length) ∧ RelP pm (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  have hnp := pm.hnp
  obtain ⟨-, hv1, hvs, -⟩ : (pm.m.pt t).1 = 0 ∧ 1 ≤ (pm.m.pt t).2.1 ∧ t.size = (pm.m.pt t).2.1 ∧
      (pm.m.pt t).2.2 = 0 := by
    rcases pm.info t hto with h | h | h
    · exact h
    · omega
    · omega
  generalize hv : (pm.m.pt t).2.1 = v at hv1 hvs
  have hvM : v ≤ M := by omega
  refine ⟨⟨some 0, some 0, some 0, false, false, s.extra ++ cutRay 0 v ++ survAll pm.d3 s v ++ raySurv pm.np s v⟩,
    ⟨by simp only [SOK]; omega, by simp only [SOK]; omega, by simp only [SOK]; omega, rfl, rfl, fun _ => rfl⟩,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => Or.inl ?_⟩, ?_⟩
  · have ht' := hrel.1 t' h
    rcases hrel.2 t' h with hx | ⟨-, h0'⟩ | ⟨hk1, hk3, hal⟩ | ⟨hr, hk'⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
    · obtain ⟨-, hv1', -, hb0⟩ : (pm.m.pt t').1 = 0 ∧ 1 ≤ (pm.m.pt t').2.1 ∧ t'.size = (pm.m.pt t').2.1 ∧
          (pm.m.pt t').2.2 = 0 := by
        rcases pm.info t' ht' with h | h | h
        · exact h
        · omega
        · omega
      have hlt : (pm.m.pt t').2.1 < v := Classical.byContradiction fun hc =>
        hne (pm.ppath t t' hto ht' h0 h0' (by omega))
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      rcases e : pm.m.pt t' with ⟨i', a', b'⟩
      rw [e] at h0' hv1' hlt hb0
      exact mem_cutRay.mpr ⟨h0', hv1', hlt, hb0⟩
    · obtain ⟨-, -, hb1, hba, -⟩ : 1 ≤ (pm.m.pt t').1 ∧ (pm.m.pt t').1 ≤ pm.np ∧ 1 ≤ (pm.m.pt t').2.2 ∧
          (pm.m.pt t').2.2 ≤ (pm.m.pt t').2.1 ∧ t'.size = (pm.m.pt t').1 + (pm.m.pt t').2.1 + (pm.m.pt t').2.2 := by
        rcases pm.info t' ht' with h | h | h
        · omega
        · exact h
        · omega
      have hlt : (pm.m.pt t').2.1 + (pm.m.pt t').1 < v + (if (pm.m.pt t').1 = 3 then pm.d3 else 0) :=
        Classical.byContradiction fun hc => hne (pm.pkill t t' hto ht' h0 hk1 hk3 (by omega))
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rcases e : pm.m.pt t' with ⟨k', a', b'⟩
      rw [e] at hk1 hk3 hal hb1 hba hlt
      exact mem_survAll pm.d3 s v k' a' b' hk1 (by omega) hb1 hba hlt hal
    · obtain ⟨-, -, ha1', hb0', -⟩ : pm.ray = true ∧ (pm.m.pt t').1 = pm.np + 1 ∧ 1 ≤ (pm.m.pt t').2.1 ∧
          (pm.m.pt t').2.2 = 0 ∧ t'.size = 2 + (pm.m.pt t').2.1 := by
        rcases pm.info t' ht' with h | h | h
        · omega
        · omega
        · exact h
      have hlt : (pm.m.pt t').2.1 + 1 < v := Classical.byContradiction fun hc =>
        hne (pm.rkill t t' hto ht' h0 hk' (by omega))
      refine List.mem_append_right _ ?_
      unfold raySurv; rw [hr]; simp only [ite_true]
      rcases e : pm.m.pt t' with ⟨k', a', b'⟩
      rw [e] at hk' ha1' hb0' hlt
      simp only at hk' ha1' hb0' hlt
      exact mem_cutRay.mpr ⟨hk', ha1', by omega, hb0'⟩
  · obtain ⟨h1, h2, h3, -, ho23, -⟩ := hok
    generalize hN : M + s.extra.length = N at h1 h2 h3
    have hN7 : 7 ≤ N := by omega
    have hvN : v ≤ N := by omega
    have s1 := surv_plane 1 v N s.r1 (by decide) (by omega) hvN h1
    have s2 := surv_plane 2 v N s.r2 (by decide) (by omega) hvN h2
    have s3 := surv_plane 3 v N s.r3 (by decide) (by omega) hvN h3
    have hZ : N ≤ run s.rph N := le_run _ N
    have fg := fin3_gain2 s.r1 s.r2 s.r3 (run s.rph N) (by omega) (SOK.mono h2 hZ) (SOK.mono h3 hZ) ho23
    have sv3 := surv3 pm.d3 v N s.r3 pm.hd3.1 hN7 hvN h3
    have hdg : pm.d3 * (run (rows 3 s.r3 N) N - N) ≤ run (rows 3 s.r3 N) N - N := by
      rcases (by have := pm.hd3.1; omega : pm.d3 = 0 ∨ pm.d3 = 1) with h | h <;> rw [h] <;> simp
    have g1 := gain_rows_mono 1 s.r1 hZ
    have g2 := gain_rows_mono 2 s.r2 hZ
    have g3 := gain_rows_mono 3 s.r3 hZ
    have hl := length_survAll pm.d3 s v
    have hry : (raySurv pm.np s v).length + v + N ≤ 2 * run s.rph N := by
      unfold raySurv MS.rph
      split
      · simp only [length_cutRay, run, g]; omega
      · simp only [run, List.length_nil]; omega
    have e1 : MS.phi ⟨some 0, some 0, some 0, false, false, s.extra ++ cutRay 0 v ++ survAll pm.d3 s v ++ raySurv pm.np s v⟩
        (M + 1) = s.extra.length + (v - 1) + (survAll pm.d3 s v).length + (raySurv pm.np s v).length := by
      simp only [MS.phi, MS.F, MS.pl, MS.rph, fin_zero, Bool.false_eq_true, ite_false, Nat.one_mul,
        List.length_append, length_cutRay, run]
      omega
    have e2 : s.phi M = 2 * fin s.pl (run s.rph N) - M := by simp [MS.phi, MS.F, hp, hN]
    rw [e1, e2]
    have : fin s.pl (run s.rph N) = fin [(3, s.r3), (2, s.r2), (1, s.r1)] (run s.rph N) := rfl
    rw [this]
    have := le_fin [(3, s.r3), (2, s.r2), (1, s.r1)] (run s.rph N)
    omega

theorem blocks_ge (y : Nat) : ∀ (L : List (Nat × Option Nat)) (Z : Nat), (∀ p ∈ L, 1 ≤ p.1) →
    ∀ q ∈ blocks y L Z, ∀ b ∈ q.1, 2 * y ≤ b
  | [], _, _, q, hq => by simp [blocks] at hq
  | p :: L, Z, h, q, hq => by
    simp only [blocks, List.mem_cons] at hq
    rcases hq with rfl | hq
    · intro b hb
      have := mem_drows hb
      have := h p (by simp)
      omega
    · exact blocks_ge y L _ (fun p' hp' => h p' (by simp [hp'])) q hq

/-- `vmove_bound` behind a kept prefix `P` of phases at most `2y`. -/
theorem vmove_bound_pre (P : List Nat) (y : Nat) (hP : ∀ a ∈ P, a ≤ 2 * y) (hy : 1 ≤ y)
    (hi lo : List (Nat × Option Nat)) (N E : Nat) (h1 : ∀ p ∈ hi, 1 ≤ p.1)
    (hord : hi.Pairwise (fun p q => p.1 ≤ q.1 + 2))
    (hfull : ∀ p ∈ hi, p.2 = none → p.1 + 2 * (y - 1) ≤ N)
    (hgain : N + E ≤ run (hi.flatMap fun p => drows p.1 y p.2 N) N) :
    fin ((hi.map fun p => (p.1, cut y p.2)) ++ lo) (run P (N + E)) ≤ fin (hi ++ lo) (run P N) := by
  rw [fin_append, fin_append]
  refine fin_mono lo ?_
  have hZ : N ≤ run P N := le_run P N
  rw [fin_cut y hi (run P N), fin_blocks y hy hi (run P N) fun p hp hn => Nat.le_trans (hfull p hp hn) hZ]
  have hB : BlockOrd (([], P) :: blocks y hi (run P N)) := by
    refine List.Pairwise.cons ?_ (blocks_ord y hy hi _ hord)
    intro q hq a ha b hb
    have := blocks_ge y hi _ h1 q hq b hb
    have := hP a ha
    omega
  have hm := merge_bound _ hB N E (by
    simp only [List.flatMap_cons, List.nil_append]
    exact Nat.le_trans hgain (run_sublist (blocks_sub y hi N _ hZ hfull) N))
  simp only [List.flatMap_cons, List.nil_append, List.append_nil, run_append] at hm
  exact hm
/-! ## Plane moves -/

def cutR (k t y : Nat) (r : Option Nat) : Option Nat := if k ≤ t then cut y r else r

def nT (x y : Nat) : Option Nat → Nat
  | none => x - y
  | some r => r + 1 - y

def loP (k : Nat) (r1 r2 : Option Nat) : List (Nat × Option Nat) :=
  match k with
  | 1 => []
  | 2 => [(1, r1)]
  | _ => [(2, r2), (1, r1)]

def toks (k x y : Nat) (s : MS) : List Pt :=
  (hiP k s.r1 s.r2 s.r3).flatMap fun p => tokRows p.1 x y (nT x y p.2)

def cutMS (k x y : Nat) (s : MS) : MS :=
  ⟨cutR k 1 y s.r1, cutR k 2 y s.r2, cutR k 3 y s.r3, s.paths, s.ray, s.extra ++ toks k x y s⟩

theorem length_toks (k x y : Nat) (s : MS) :
    (toks k x y s).length = ((hiP k s.r1 s.r2 s.r3).map fun p => tok x y p.2).sum := by
  unfold toks
  rw [length_flatMap_sum]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [length_tokRows]
  cases p.2 <;> rfl

theorem pl_split (k : Nat) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (s : MS) :
    s.pl = hiP k s.r1 s.r2 s.r3 ++ loP k s.r1 s.r2 := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> rfl

theorem pl_cut (k x y : Nat) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (s : MS) :
    (cutMS k x y s).pl = ((hiP k s.r1 s.r2 s.r3).map fun p => (p.1, cut y p.2)) ++ loP k s.r1 s.r2 := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> simp [cutMS, MS.pl, cutR, hiP, loP]

theorem hiP_last (k : Nat) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (s : MS) :
    (hiP k s.r1 s.r2 s.r3).getLast? = some (k, s.rr k) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> rfl

theorem mem_hiP (k j : Nat) (hk1 : 1 ≤ k) (hk : k ≤ j) (hj3 : j ≤ 3) (s : MS) :
    (j, s.rr j) ∈ hiP k s.r1 s.r2 s.r3 := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;> simp [hiP, MS.rr]
  · rcases (by omega : j = 2 ∨ j = 3) with rfl | rfl <;> simp [hiP, MS.rr]
  · obtain rfl : j = 3 := by omega
    simp [hiP, MS.rr]

theorem hiP_ord (k : Nat) (r1 r2 r3 : Option Nat) :
    (hiP k r1 r2 r3).Pairwise (fun p q => p.1 ≤ q.1 + 2) := by
  unfold hiP; split <;> simp

theorem rr_cut (k x y j : Nat) (s : MS) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    (cutMS k x y s).rr j = cutR k j y (s.rr j) := by
  rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;> rfl

theorem oge_cut_right {a b : Option Nat} (y : Nat) (h : oge a b = true) : oge a (cut y b) = true := by
  cases a with
  | none => rfl
  | some a => cases b with
    | none => simp [oge] at h
    | some b => simp only [cut, oge, decide_eq_true_eq] at h ⊢; omega

theorem oge_cut_cut {a b : Option Nat} (y : Nat) (h : oge a b = true) : oge (cut y a) (cut y b) = true := by
  cases a with
  | none => cases b <;> simp [cut, oge] <;> omega
  | some a => cases b with
    | none => simp [oge] at h
    | some b => simp only [cut, oge, decide_eq_true_eq] at h ⊢; omega

theorem SOK_cut {t N y : Nat} {r : Option Nat} (h : SOK t N r) (hy : t + 2 * (y - 1) ≤ N) : SOK t N (cut y r) := by
  cases r with
  | none => simp only [cut, SOK]; omega
  | some r => simp only [SOK] at h; simp only [cut, SOK]; omega

theorem SOK_cutR {k t N N' y : Nat} {r : Option Nat} (h : SOK t N r) (hN : N ≤ N')
    (hy : t + 2 * (y - 1) ≤ N) : SOK t N' (cutR k t y r) := by
  unfold cutR; split
  · exact SOK.mono (SOK_cut h hy) hN
  · exact SOK.mono h hN

theorem alive_cut {r : Option Nat} {b y : Nat} (h : MS.alive r b) (hb : b < y) : MS.alive (cut y r) b := by
  cases r with
  | none => simp only [cut, MS.alive]; omega
  | some r => simp only [MS.alive] at h; simp only [cut, MS.alive]; omega

theorem gain_plane (np k x y N : Nat) (s : MS) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hy : 1 ≤ y) (hxy : y ≤ x)
    (hlegal : k + x + y ≤ N) (hok : s.Ok np N) (hal : MS.alive (s.rr k) y) :
    gainOK x y N (hiP k s.r1 s.r2 s.r3) = true := by
  obtain ⟨h1, h2, h3, ho12, ho23, -⟩ := hok
  have hl := hiP_last k hk1 hk3 s
  cases e : s.rr k with
  | none => rw [e] at hl; exact mi_B k x y N s.r1 s.r2 s.r3 hk1 hk3 hy hxy hlegal h1 h2 h3 ho23 hl
  | some rs =>
    rw [e] at hl hal
    exact mi_A k x y N s.r1 s.r2 s.r3 hk1 hk3 hy hxy hlegal h1 h2 h3 ho12 ho23 rs hl hal

theorem step_plane (pm : PM o) (A : Tree → Prop) (s : MS) (M : Nat) (hok : s.Ok pm.np (M + s.extra.length))
    (hrel : RelP pm A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (hk1 : 1 ≤ (pm.m.pt t).1)
    (hk3 : (pm.m.pt t).1 ≤ pm.np) (hal : MS.alive (s.rr (pm.m.pt t).1) (pm.m.pt t).2.2) :
    ∃ s' : MS, s'.Ok pm.np (M + 1 + s'.extra.length) ∧ RelP pm (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  have hnp := pm.hnp
  obtain ⟨-, -, hy, hxy, hts⟩ : 1 ≤ (pm.m.pt t).1 ∧ (pm.m.pt t).1 ≤ pm.np ∧ 1 ≤ (pm.m.pt t).2.2 ∧
      (pm.m.pt t).2.2 ≤ (pm.m.pt t).2.1 ∧ t.size = (pm.m.pt t).1 + (pm.m.pt t).2.1 + (pm.m.pt t).2.2 := by
    rcases pm.info t hto with h | h | h
    · omega
    · exact h
    · omega
  have hk3' : (pm.m.pt t).1 ≤ 3 := by omega
  generalize hk : (pm.m.pt t).1 = k at hk1 hk3 hk3' hal hts
  generalize hx : (pm.m.pt t).2.1 = x at hxy hts
  generalize hyy : (pm.m.pt t).2.2 = y at hy hxy hts hal
  generalize hN : M + s.extra.length = N at hok
  have hlegal : k + x + y ≤ N := by omega
  have hNK : M + 1 + (cutMS k x y s).extra.length = N + (1 + (toks k x y s).length) := by
    simp only [cutMS, List.length_append]; omega
  refine ⟨cutMS k x y s, ?_, ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · -- invariants
    rw [hNK]
    obtain ⟨h1, h2, h3, ho12, ho23, h6⟩ := hok
    have hle : N ≤ N + (1 + (toks k x y s).length) := by omega
    refine ⟨SOK_cutR h1 hle (by omega), SOK_cutR h2 hle (by omega), SOK_cutR h3 hle (by omega), ?_, ?_, ?_⟩
    · show oge (cutR k 1 y s.r1) (cutR k 2 y s.r2) = true
      unfold cutR
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · simp only [Nat.le_refl, ite_true, show (1:Nat) ≤ 2 by decide]; exact oge_cut_cut y ho12
      · simp only [show ¬ (2:Nat) ≤ 1 by decide, Nat.le_refl, ite_true, ite_false]; exact oge_cut_right y ho12
      · simp only [show ¬ (3:Nat) ≤ 1 by decide, show ¬ (3:Nat) ≤ 2 by decide, ite_false]; exact ho12
    · show oge (cutR k 2 y s.r2) (cutR k 3 y s.r3) = true
      unfold cutR
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · simp only [show (1:Nat) ≤ 2 by decide, show (1:Nat) ≤ 3 by decide, ite_true]; exact oge_cut_cut y ho23
      · simp only [Nat.le_refl, show (2:Nat) ≤ 3 by decide, ite_true]; exact oge_cut_cut y ho23
      · simp only [show ¬ (3:Nat) ≤ 2 by decide, Nat.le_refl, ite_true, ite_false]; exact oge_cut_right y ho23
    · intro h2'
      show cutR k 3 y s.r3 = some 0
      rw [h6 h2']
      unfold cutR; rw [if_pos (by omega)]
      simp [cut]
  · -- covering
    have ht' := hrel.1 t' h
    rcases hrel.2 t' h with hx' | hp | ⟨hk1', hk3', hal'⟩ | hry
    · exact Or.inl (List.mem_append_left _ hx')
    · exact Or.inr (Or.inl hp)
    · obtain ⟨-, -, hb1', hba', -⟩ : 1 ≤ (pm.m.pt t').1 ∧ (pm.m.pt t').1 ≤ pm.np ∧ 1 ≤ (pm.m.pt t').2.2 ∧
          (pm.m.pt t').2.2 ≤ (pm.m.pt t').2.1 ∧
          t'.size = (pm.m.pt t').1 + (pm.m.pt t').2.1 + (pm.m.pt t').2.2 := by
        rcases pm.info t' ht' with h | h | h
        · omega
        · exact h
        · omega
      by_cases hkk : k ≤ (pm.m.pt t').1
      · by_cases hby : (pm.m.pt t').2.2 < y
        · refine Or.inr (Or.inr (Or.inl ⟨hk1', hk3', ?_⟩))
          rw [rr_cut k x y _ s hk1' (by omega)]
          unfold cutR; rw [ite_eq_left_iff.mpr (fun h => absurd hkk h)]
          exact alive_cut hal' hby
        · have hax : (pm.m.pt t').2.1 < x := Classical.byContradiction fun hc =>
            hne (pm.cross t t' hto ht' (by omega) (by omega) hk3' (by omega) (by omega))
          refine Or.inl (List.mem_append_right _ ?_)
          unfold toks
          refine List.mem_flatMap.mpr ⟨_, mem_hiP k _ hk1 hkk (by omega) s, ?_⟩
          rcases e : pm.m.pt t' with ⟨k', a', b'⟩
          rw [e] at hal' hb1' hba' hax hby hkk hk1' hk3'
          simp only at hal' hb1' hba' hax hby hkk ⊢
          rw [mem_tokRows]
          cases er : s.rr k' with
          | none => simp only [nT]; exact ⟨trivial, by omega, by omega, hba', hax⟩
          | some r =>
            rw [er] at hal'; simp only [MS.alive] at hal'
            simp only [nT]; exact ⟨trivial, by omega, by omega, hba', hax⟩
      · refine Or.inr (Or.inr (Or.inl ⟨hk1', hk3', ?_⟩))
        rw [rr_cut k x y _ s hk1' (by omega)]
        unfold cutR; rw [ite_eq_right_iff.mpr (fun h => absurd h hkk)]
        exact hal'
    · exact Or.inr (Or.inr (Or.inr hry))
  · -- the potential
    have hg := gain_plane pm.np k x y N s hk1 hk3' hy hxy hlegal hok hal
    unfold gainOK at hg
    simp only [decide_eq_true_eq] at hg
    rw [← length_toks] at hg
    have hhi : ∀ p ∈ hiP k s.r1 s.r2 s.r3, 1 ≤ p.1 ∧ p.1 ≤ 3 := by
      intro p hp
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;>
        simp [hiP] at hp <;> rcases hp with rfl | rfl | rfl <;> simp_all
    have hv := vmove_bound_pre s.rph y (fun a ha => by unfold MS.rph at ha; split at ha <;> simp at ha <;> omega) hy
      (hiP k s.r1 s.r2 s.r3)
      (loP k s.r1 s.r2) N (1 + (toks k x y s).length) (fun p hp => (hhi p hp).1)
      (hiP_ord k _ _ _) (fun p hp _ => by have := (hhi p hp).2; omega) (by omega)
    rw [← pl_cut k x y hk1 hk3', ← pl_split k hk1 hk3'] at hv
    show MS.F _ (M + 1 + (cutMS k x y s).extra.length) - (M + 1) + 1 ≤ MS.F s (M + s.extra.length) - M
    rw [hNK, hN]
    have hF : (cutMS k x y s).F (N + (1 + (toks k x y s).length)) ≤ s.F N := by
      unfold MS.F
      have e1 : (cutMS k x y s).paths = s.paths := rfl
      have e2 : (cutMS k x y s).rph = s.rph := rfl
      rw [e1, e2]
      split <;> omega
    have := (cutMS k x y s).le_F (N + (1 + (toks k x y s).length))
    omega

theorem stepP (pm : PM o) (A : Tree → Prop) (s : MS) (M : Nat) (hM : 7 ≤ M)
    (hok : s.Ok pm.np (M + s.extra.length)) (hrel : RelP pm A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) :
    ∃ s' : MS, s'.Ok pm.np (M + 1 + s'.extra.length) ∧ RelP pm (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  rcases hrel.2 t ht with hx | ⟨hp, h0⟩ | ⟨hk1, hk3, hal⟩ | ⟨hr, hk⟩
  · exact step_tok pm A s M hok hrel t ht hx
  · exact step_path pm A s M hM hok hrel t ht hsz hp h0
  · exact step_plane pm A s M hok hrel t ht hsz hk1 hk3 hal
  · exact step_ray pm A s M hok hrel t ht hsz hr hk

/-- Every continuation of the opening is at most the potential of a covering start state. -/
theorem pm_bound (pm : PM o) (init : MS) (hok : init.Ok pm.np 7) (hex : init.extra = [])
    (hcov : ∀ t, Alive o t → init.Live pm.np (pm.m.pt t)) (seq : List Tree) (h : Continues o seq) :
    seq.length - 3 ≤ init.phi 7 := by
  suffices key : ∀ n k (s : MS), seq.length - k = n → 3 ≤ k → s.Ok pm.np (k + 4 + s.extra.length) →
      RelP pm (AliveAt o seq k) s → seq.length - k ≤ s.phi (k + 4) by
    exact key _ 3 _ rfl (Nat.le_refl _) (by rw [hex]; exact hok) ⟨fun t ht => ht.1, fun t ht => hcov t ht.1⟩
  intro n
  induction n with
  | zero => intro k s hn _ _ _; omega
  | succ n ih =>
    intro k s hn hk hok hrel
    have hks : k < seq.length := by omega
    have hA : AliveAt o seq k seq[k] :=
      ⟨fun x hx => h.2.2 x hx k hks hk, fun j hj h3 hjk => h.2.1 j k hjk hks h3⟩
    have hsz : seq[k].size ≤ k + 4 := h.1 k hks hk
    obtain ⟨s', hok', hrel', hphi⟩ := stepP pm (AliveAt o seq k) s (k + 4) (by omega) hok hrel seq[k] hA hsz
    have hrel'' : RelP pm (AliveAt o seq (k + 1)) s' :=
      ⟨fun t ht => ht.1, fun t ht => hrel'.2 t ⟨⟨ht.1, fun j hj h3 hjk => ht.2 j hj h3 (by omega)⟩,
        ht.2 k hks hk (by omega)⟩⟩
    have e : k + 4 + 1 = k + 1 + 4 := by omega
    rw [e] at hphi hok'
    have := ih (k + 1) s' (by omega) (by omega) hok' hrel''
    omega
