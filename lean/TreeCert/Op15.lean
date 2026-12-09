import TreeCert.Op19

/-!
# Opening #15 (`(()()())`, `(((()())))`, `(((())())())`): the tie

Planes 1, 2, the ray `R(a)` (offset 4), one token and the paths. Potential: the ray's phase first,
counting the killer tokens `V(1;1,1)`, `V(1;2,1)`, `V(2;1,1)` (which embed in every ray tree) only
after it, then planes 2, 1, then the paths. Its start value is exactly `restBound`.
-/

open Tree Phase MP

def o15 : List Tree := openings97.getD 15 []

def B15 : List Box :=
  [⟨.leaf, [0], [0]⟩, ⟨.bin .leaf .leaf, [0, 0, 0], [1, 2]⟩, ⟨.bin .leaf .leaf, [1, 0, 0], [1, 2]⟩,
    ⟨sh5, [0, 0, 0, 0, 0], [4]⟩, ⟨sh7, [0, 0, 0, 0, 0, 0, 0], []⟩]

theorem hB15 : pruneBoxes (genBoxes o15 6 7) = B15 := by native_decide
theorem hT15 : T1s ∈ o15 := by native_decide
theorem hdead15 : deadAt o15 7 = true := by native_decide
theorem hcov15 : skelCovered o15 6 7 B15 = true := by native_decide
theorem hwf15 : B15.all (Box.wf 6) = true := by native_decide

noncomputable def m15 : Model o15 := skelModel o15 hT15 6 7 (by decide) B15 hdead15 hcov15 hwf15

theorem info15 {t : Tree} (ht : Alive o15 t) :
    ((m15.pt t).1 = 0 ∧ 1 ≤ (m15.pt t).2.1 ∧ Equiv t (pth ((m15.pt t).2.1 - 1)) ∧ t.size = (m15.pt t).2.1 ∧
      (m15.pt t).2.2 = 0) ∨
    (1 ≤ (m15.pt t).1 ∧ (m15.pt t).1 ≤ 2 ∧ 1 ≤ (m15.pt t).2.2 ∧ (m15.pt t).2.2 ≤ (m15.pt t).2.1 ∧
      t.size = (m15.pt t).1 + (m15.pt t).2.1 + (m15.pt t).2.2 ∧
      Equiv t (V3 (m15.pt t).1 (m15.pt t).2.1 (m15.pt t).2.2)) ∨
    ((m15.pt t).1 = 3 ∧ 1 ≤ (m15.pt t).2.1 ∧ (m15.pt t).2.2 = 0 ∧ t.size = 4 + (m15.pt t).2.1 ∧
      Equiv t (Rb 1 (m15.pt t).2.1)) ∨
    (m15.pt t = (4, 0, 0)) := by
  obtain ⟨b, k, s, ks, h⟩ := skInfo hT15 (by decide : 1 ≤ 7) hdead15 hcov15 hwf15 ht
  have hin := m15.in_fam t ht
  have hpt : m15.pt t = skPt 6 B15 t := rfl
  have hk5 : k < 5 := h.hk
  have hb := h.hb
  rw [hpt] at hin ⊢
  have hfst := skPt_fst h
  have hfam : m15.fams.getD (skPt 6 B15 t).1 dfltFam = b.fspec := by
    show (B15.map Box.fspec).getD _ dfltFam = _
    rw [hfst, fams_getD h.hk, hb]
  rw [hfam] at hin
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
  · left
    have hp := skel_path_info (C := 6) (boxes := B15) (pk := 0) (by decide) rfl rfl h hfst
    have hbv : b = ⟨.leaf, [0], [0]⟩ := by rw [← hb]; rfl
    subst hbv
    simp only [Box.fspec, Box.off, InFam, List.length_singleton, Shape.nv] at hin
    exact ⟨hfst, hin.1, hp, by simpa using hin.2.2, hin.2.1⟩
  rotate_left 2
  · -- the ray
    right; right; left
    have hbv : b = ⟨sh5, [0, 0, 0, 0, 0], [4]⟩ := by rw [← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, k3, k4, rfl⟩ : ∃ k0 k1 k2 k3 k4, ks = [k0, k1, k2, k3, k4] := by
      match ks, hlen with | [k0, k1, k2, k3, k4], _ => exact ⟨k0, k1, k2, k3, k4, rfl⟩
    have h0 := h.agree 0 (by simp)
    have h1 := h.agree 1 (by simp)
    have h2 := h.agree 2 (by simp)
    have h3 := h.agree 3 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
    subst h0 h1 h2 h3
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hfst ⊢
    have hfs : (⟨sh5, [0, 0, 0, 0, 0], [4]⟩ : Box).fspec = ⟨.ray, 4⟩ := rfl
    rw [hfs] at hin
    simp only [InFam, List.getD_cons_zero, List.getD_cons_succ] at hin ⊢
    refine ⟨trivial, by omega, trivial, by omega, ?_⟩
    have he := h.equiv
    unfold Rb
    simp only [show k4 + 1 - 1 = k4 by omega]
    exact he
  · -- the token
    right; right; right
    have hbf : b.fspec = ⟨.tok 1, 0⟩ := by rw [← hb]; rfl
    rw [hbf] at hin
    simp only [InFam] at hin
    rcases e : skPt 6 B15 t with ⟨k', a', b'⟩
    rw [e] at hfst hin
    simp only at hfst hin
    rw [hfst, show a' = 0 by omega, hin.2]
  all_goals
    right; left
    obtain ⟨b0, hbv⟩ : ∃ b0, b = ⟨.bin .leaf .leaf, [b0, 0, 0], [1, 2]⟩ := ⟨_, by rw [← hb]; rfl⟩
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, rfl⟩ : ∃ k0 k1 k2, ks = [k0, k1, k2] := by
      match ks, hlen with | [k0, k1, k2], _ => exact ⟨k0, k1, k2, rfl⟩
    have h0 := h.agree 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    have hb0 : b0 + 1 = (skPt 6 B15 t).1 := by
      rw [hfst]; have := congrArg Box.base hb; simp [B15] at this; omega
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hb0 ⊢
    rw [fspec_V] at hin
    simp only [InFam] at hin
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hin hb0 ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    have he := h.equiv
    unfold V3
    rw [show k1 + 1 - 1 = k1 by omega, show k2 + 1 - 1 = k2 by omega]
    have e0 : ∀ c, b0 + 1 = c → c - 1 = k0 := fun c hc => by omega
    rw [e0 _ hb0]
    exact he

/-! ## Killers, token counting -/

def isK (p : Pt) : Prop := p = (1, 1, 1) ∨ p = (1, 2, 1) ∨ p = (2, 1, 1)

theorem killer_le_ray {t t' : Tree} (ht : Alive o15 t) (ht' : Alive o15 t') (hk : isK (m15.pt t))
    (h3 : (m15.pt t').1 = 3) : Emb t t' := by
  rcases info15 ht' with ⟨h0, -⟩ | ⟨-, h2, -⟩ | ⟨-, ha1, -, -, he'⟩ | h4
  · omega
  · omega
  rotate_left
  · rw [h4] at h3; simp at h3
  rcases info15 ht with ⟨h0, -⟩ | ⟨-, -, -, -, -, he⟩ | ⟨h3', -⟩ | h4
  · rcases hk with e | e | e <;> rw [e] at h0 <;> simp at h0
  rotate_left
  · rcases hk with e | e | e <;> rw [e] at h3' <;> simp at h3'
  · rcases hk with e | e | e <;> rw [e] at h4 <;> simp at h4
  refine Equiv.trans3 he he' ?_
  rw [Rb_eq]
  simp only [show ¬ (2 ≤ 1) by decide, show ¬ (3 ≤ 1) by decide, ite_false]
  rcases hk with e | e | e <;> rw [e] <;> simp only [V3_eq, chainU]
  · exact Emb.child (by simp [chainU]) (Emb.refl _)
  · refine Emb.root (as := [pth 1, pth 0]) (bs := [_, _]) id (fun _ _ h => h) fun i => ?_
    match i with
    | ⟨0, _⟩ => exact emb_pth_left (Emb.leaf_emb _)
    | ⟨1, _⟩ => exact Emb.leaf_emb _
  · exact emb_left (Emb.refl _)

theorem tsum_L1 {A A' : Nat} (h : 2 * A ≤ A') : ∀ n, 2 * tsum A n ≤ tsum A' n
  | 0 => by simp [tsum]
  | n + 1 => by simp only [tsum]; have := tsum_L1 h n; omega

theorem tsum_L0 {A A' : Nat} (h : 2 * A ≤ A' + 1) : ∀ n, 2 * tsum A n ≤ tsum A' n + 1
  | 0 => by simp [tsum]
  | 1 => by simp [tsum]; omega
  | n + 2 => by
    have := tsum_L0 h (n + 1)
    show 2 * (tsum A (n + 1) + (A - (n + 1))) ≤ tsum A' (n + 1) + (A' - (n + 1)) + 1
    omega

theorem tsum_L2 {A A' : Nat} (h : 2 * A + 1 ≤ A') : ∀ n, 1 ≤ n → 2 * tsum A n + 1 ≤ tsum A' n
  | 0, h0 => absurd h0 (by decide)
  | 1, _ => by simp [tsum]; omega
  | n + 2, _ => by
    have := tsum_L2 h (n + 1) (by omega)
    show 2 * (tsum A (n + 1) + (A - (n + 1))) + 1 ≤ tsum A' (n + 1) + (A' - (n + 1))
    omega

theorem tokRows_take (t X κ n : Nat) (hκ : κ ≤ X - 1) (hn : 1 ≤ n) :
    (tokRows t X 1 n).take κ = (List.range κ).map fun i => (t, 1 + i, 1) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  unfold tokRows
  rw [List.range_succ_eq_map, List.flatMap_cons]
  rw [List.take_append_of_le_length (by simp; omega)]
  rw [← List.map_take, List.take_range]
  simp only [Nat.add_zero, show min κ (X - 1 - 0) = κ by omega]

theorem mem_take_range {t κ : Nat} {p : Pt} (h : p ∈ (List.range κ).map fun i => (t, 1 + i, 1)) :
    ∃ i, i < κ ∧ p = (t, 1 + i, 1) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp hi, rfl⟩

/-! ## The relaxed game of the tie -/

structure TS where
  r1 : Option Nat
  r2 : Option Nat
  ray : Bool
  paths : Bool
  extra : List Pt
  kx : List Pt

namespace TS

def rr (s : TS) : Nat → Option Nat
  | 1 => s.r1
  | 2 => s.r2
  | _ => some 0

def pl (s : TS) : List (Nat × Option Nat) := [(3, some 0), (2, s.r2), (1, s.r1)]

/-- Limit where the planes start: the ray doubles, killer tokens come after it. -/
def Zof (s : TS) (N : Nat) : Nat := (if s.ray then 2 * N - 4 else N) + s.kx.length

def F (s : TS) (N : Nat) : Nat := (if s.paths then 2 else 1) * fin s.pl (s.Zof N)

def phi (s : TS) (M : Nat) : Nat := s.F (M + s.extra.length) - M

def Live (s : TS) (p : Pt) : Prop :=
  p ∈ s.extra ∨ p ∈ s.kx ∨ (s.paths = true ∧ p.1 = 0) ∨
    (1 ≤ p.1 ∧ p.1 ≤ 2 ∧ MS.alive (s.rr p.1) p.2.2) ∨ (s.ray = true ∧ p.1 = 3)

def Ok (s : TS) (N : Nat) : Prop :=
  SOK 1 N s.r1 ∧ SOK 2 N s.r2 ∧ oge s.r1 s.r2 = true ∧ (s.ray = false → s.kx = []) ∧ ∀ p ∈ s.kx, isK p

theorem le_Zof (s : TS) {N : Nat} (hN : 4 ≤ N) : N ≤ s.Zof N := by
  unfold Zof; split <;> omega

theorem le_F (s : TS) {N : Nat} (_hN : 4 ≤ N) : s.Zof N ≤ s.F N := by
  unfold F
  have := le_fin s.pl (s.Zof N)
  split <;> omega

end TS

def Rel15 (A : Tree → Prop) (s : TS) : Prop := (∀ t, A t → Alive o15 t) ∧ ∀ t, A t → s.Live (m15.pt t)

theorem TS.F_le {s s' : TS} {N N' : Nat} (hp : s'.paths = s.paths) (hpl : s'.pl = s.pl)
    (h : s'.Zof N' ≤ s.Zof N) : s'.F N' ≤ s.F N := by
  unfold TS.F; rw [hp, hpl]
  have := fin_mono s.pl h
  split <;> omega

theorem step15_tok (A : Tree → Prop) (s : TS) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel15 A s) (t : Tree) (ht : A t) (hx : m15.pt t ∈ s.extra) :
    ∃ s' : TS, s'.Ok (M + 1 + s'.extra.length) ∧ Rel15 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hlen := List.length_erase_of_mem hx
  have hpos : 0 < s.extra.length := List.length_pos_of_mem hx
  have eN : M + 1 + (s.extra.erase (m15.pt t)).length = M + s.extra.length := by omega
  refine ⟨{ s with extra := s.extra.erase (m15.pt t) }, ?_, ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · show TS.Ok _ (M + 1 + (s.extra.erase (m15.pt t)).length)
    rw [eN]; exact hok
  · rcases hrel.2 t' h with hx' | hr
    · left
      show m15.pt t' ∈ s.extra.erase (m15.pt t)
      by_cases he : m15.pt t' = m15.pt t
      · exact absurd (m15.ord t t' (hrel.1 t ht) (hrel.1 t' h) (by rw [he]) (by rw [he]; exact ptle_refl _ _)) hne
      · exact (List.mem_erase_of_ne he).mpr hx'
    · exact Or.inr hr
  · show TS.F _ (M + 1 + (s.extra.erase (m15.pt t)).length) - (M + 1) + 1 ≤ TS.F s (M + s.extra.length) - M
    rw [eN]
    have : TS.F { s with extra := s.extra.erase (m15.pt t) } = s.F := rfl
    rw [this]
    have := s.le_Zof (show 4 ≤ M + s.extra.length by omega)
    have := s.le_F (show 4 ≤ M + s.extra.length by omega)
    omega

theorem info15_ray {t : Tree} (ht : Alive o15 t) (h3 : (m15.pt t).1 = 3) :
    1 ≤ (m15.pt t).2.1 ∧ (m15.pt t).2.2 = 0 ∧ t.size = 4 + (m15.pt t).2.1 ∧ Equiv t (Rb 1 (m15.pt t).2.1) := by
  rcases info15 ht with h | h | h | h
  · omega
  · omega
  · exact h.2
  · rw [h] at h3; simp at h3

theorem step15_killer (A : Tree → Prop) (s : TS) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel15 A s) (t : Tree) (ht : A t) (hx : m15.pt t ∈ s.kx) :
    ∃ s' : TS, s'.Ok (M + 1 + s'.extra.length) ∧ Rel15 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  obtain ⟨h1, h2, h12, hray, hk⟩ := hok
  have hr : s.ray = true := by
    cases e : s.ray
    · rw [hray e] at hx; simp at hx
    · rfl
  have hlen := List.length_erase_of_mem hx
  have hpos : 0 < s.kx.length := List.length_pos_of_mem hx
  refine ⟨⟨s.r1, s.r2, false, s.paths, s.extra ++ s.kx.erase (m15.pt t), []⟩, ?_,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · have hle : M + s.extra.length ≤ M + 1 + (s.extra ++ s.kx.erase (m15.pt t)).length := by
      simp only [List.length_append]; omega
    exact ⟨SOK.mono h1 hle, SOK.mono h2 hle, h12, fun _ => rfl, by simp⟩
  · rcases hrel.2 t' h with hx' | hk' | hp | hpl | ⟨-, h3⟩
    · exact Or.inl (List.mem_append_left _ hx')
    · left
      refine List.mem_append_right _ ?_
      by_cases he : m15.pt t' = m15.pt t
      · exact absurd (m15.ord t t' (hrel.1 t ht) (hrel.1 t' h) (by rw [he]) (by rw [he]; exact ptle_refl _ _)) hne
      · exact (List.mem_erase_of_ne he).mpr hk'
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hpl)))
    · exact absurd (killer_le_ray (hrel.1 t ht) (hrel.1 t' h) (hk _ hx) h3) hne
  · show TS.F _ (M + 1 + (s.extra ++ s.kx.erase (m15.pt t)).length) - (M + 1) + 1 ≤ TS.F s (M + s.extra.length) - M
    have hz : TS.Zof ⟨s.r1, s.r2, false, s.paths, s.extra ++ s.kx.erase (m15.pt t), []⟩
        (M + 1 + (s.extra ++ s.kx.erase (m15.pt t)).length) ≤ s.Zof (M + s.extra.length) := by
      unfold TS.Zof; rw [hr]; simp only [List.length_append, Bool.false_eq_true, ite_false, ite_true,
        List.length_nil]; omega
    have hF := TS.F_le (s := s) (s' := ⟨s.r1, s.r2, false, s.paths, s.extra ++ s.kx.erase (m15.pt t), []⟩) rfl rfl hz
    have := TS.le_Zof ⟨s.r1, s.r2, false, s.paths, s.extra ++ s.kx.erase (m15.pt t), []⟩
      (show 4 ≤ M + 1 + (s.extra ++ s.kx.erase (m15.pt t)).length by omega)
    have := TS.le_F ⟨s.r1, s.r2, false, s.paths, s.extra ++ s.kx.erase (m15.pt t), []⟩
      (show 4 ≤ M + 1 + (s.extra ++ s.kx.erase (m15.pt t)).length by omega)
    omega

theorem step15_ray (A : Tree → Prop) (s : TS) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel15 A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (hr : s.ray = true)
    (h3 : (m15.pt t).1 = 3) :
    ∃ s' : TS, s'.Ok (M + 1 + s'.extra.length) ∧ Rel15 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  obtain ⟨h1, h2, h12, -, -⟩ := hok
  have hto := hrel.1 t ht
  obtain ⟨ha1, -, hts, he⟩ := info15_ray hto h3
  generalize ha : (m15.pt t).2.1 = a at ha1 hts he
  refine ⟨⟨s.r1, s.r2, false, s.paths, s.extra ++ s.kx ++ cutRay 3 a, []⟩, ?_,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · have hle : M + s.extra.length ≤ M + 1 + (s.extra ++ s.kx ++ cutRay 3 a).length := by
      simp only [List.length_append]; omega
    exact ⟨SOK.mono h1 hle, SOK.mono h2 hle, h12, fun _ => rfl, by simp⟩
  · rcases hrel.2 t' h with hx' | hk' | hp | hpl | ⟨-, h3'⟩
    · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ hx'))
    · exact Or.inl (List.mem_append_left _ (List.mem_append_right _ hk'))
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hpl)))
    · obtain ⟨ha1', hb0', -, he'⟩ := info15_ray (hrel.1 t' h) h3'
      have hlt : (m15.pt t').2.1 < a := Classical.byContradiction fun hc =>
        hne (Equiv.trans3 he he' (Rb_le (Nat.le_refl _) (by omega)))
      refine Or.inl (List.mem_append_right _ ?_)
      rcases e : m15.pt t' with ⟨k', a', b'⟩
      rw [e] at h3' ha1' hb0' hlt
      exact mem_cutRay.mpr ⟨h3', ha1', hlt, hb0'⟩
  · show TS.F _ (M + 1 + (s.extra ++ s.kx ++ cutRay 3 a).length) - (M + 1) + 1 ≤ TS.F s (M + s.extra.length) - M
    have hz : TS.Zof ⟨s.r1, s.r2, false, s.paths, s.extra ++ s.kx ++ cutRay 3 a, []⟩
        (M + 1 + (s.extra ++ s.kx ++ cutRay 3 a).length) ≤ s.Zof (M + s.extra.length) := by
      unfold TS.Zof; rw [hr]; simp only [List.length_append, length_cutRay, Bool.false_eq_true, ite_false,
        ite_true, List.length_nil]; omega
    have hF := TS.F_le (s := s) (s' := ⟨s.r1, s.r2, false, s.paths, s.extra ++ s.kx ++ cutRay 3 a, []⟩) rfl rfl hz
    have := TS.le_Zof ⟨s.r1, s.r2, false, s.paths, s.extra ++ s.kx ++ cutRay 3 a, []⟩
      (show 4 ≤ M + 1 + (s.extra ++ s.kx ++ cutRay 3 a).length by omega)
    have := TS.le_F ⟨s.r1, s.r2, false, s.paths, s.extra ++ s.kx ++ cutRay 3 a, []⟩
      (show 4 ≤ M + 1 + (s.extra ++ s.kx ++ cutRay 3 a).length by omega)
    omega

theorem info15_path {t : Tree} (ht : Alive o15 t) (h0 : (m15.pt t).1 = 0) :
    1 ≤ (m15.pt t).2.1 ∧ Equiv t (pth ((m15.pt t).2.1 - 1)) ∧ t.size = (m15.pt t).2.1 ∧ (m15.pt t).2.2 = 0 := by
  rcases info15 ht with h | h | h | h
  · exact h.2
  · omega
  · omega
  · rw [h] at h0; simp at h0

theorem info15_plane {t : Tree} (ht : Alive o15 t) (h1 : 1 ≤ (m15.pt t).1) (h2 : (m15.pt t).1 ≤ 2) :
    1 ≤ (m15.pt t).2.2 ∧ (m15.pt t).2.2 ≤ (m15.pt t).2.1 ∧
      t.size = (m15.pt t).1 + (m15.pt t).2.1 + (m15.pt t).2.2 ∧
      Equiv t (V3 (m15.pt t).1 (m15.pt t).2.1 (m15.pt t).2.2) := by
  rcases info15 ht with h | h | h | h
  · omega
  · exact h.2.2
  · omega
  · rw [h] at h2; simp at h2

theorem pth_le_V3 {v k a b : Nat} (hv : v ≤ k + a) (ha : 1 ≤ a) (hk : 1 ≤ k) : Emb (pth (v - 1)) (V3 k a b) := by
  have hr := emb_pth_root (.bin .leaf .leaf) [k - 1, a - 1, b - 1] rfl 1 (by decide) (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hr
  exact Emb.trans (emb_pth (by omega)) hr

def raySurv15 (s : TS) (v : Nat) : List Pt := if s.ray then cutRay 3 (v - 1) else []

def pathPost (s : TS) (v : Nat) : TS :=
  ⟨some 0, some 0, false, false, s.extra ++ s.kx ++ cutRay 0 v ++
    tokRows 2 (v - 2) 1 (nP (v - 2) s.r2) ++ tokRows 1 (v - 1) 1 (nP (v - 1) s.r1) ++ raySurv15 s v, []⟩

theorem step15_path (A : Tree → Prop) (s : TS) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel15 A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (hp : s.paths = true)
    (h0 : (m15.pt t).1 = 0) :
    ∃ s' : TS, s'.Ok (M + 1 + s'.extra.length) ∧ Rel15 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  obtain ⟨h1, h2, -, hray, -⟩ := hok
  have hto := hrel.1 t ht
  obtain ⟨hv1, he, hvs, -⟩ := info15_path hto h0
  generalize hv : (m15.pt t).2.1 = v at hv1 he hvs
  have hvM : v ≤ M := by omega
  refine ⟨pathPost s v, ⟨by simp only [pathPost, SOK]; omega, by simp only [pathPost, SOK]; omega, rfl,
    fun _ => rfl, by simp [pathPost]⟩, ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => Or.inl ?_⟩, ?_⟩
  · have ht' := hrel.1 t' h
    unfold pathPost
    simp only [List.append_assoc]
    rcases hrel.2 t' h with hx | hk | ⟨-, h0'⟩ | ⟨hk1, hk2, hal⟩ | ⟨hr, h3⟩
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_append_left _ hk)
    · obtain ⟨hv1', he', -, hb0⟩ := info15_path ht' h0'
      have hlt : (m15.pt t').2.1 < v := Classical.byContradiction fun hc =>
        hne (Emb.trans he.1 (Emb.trans (emb_pth (by omega)) he'.2.1))
      refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
      rcases e : m15.pt t' with ⟨i', a', b'⟩
      rw [e] at h0' hv1' hlt hb0
      exact mem_cutRay.mpr ⟨h0', hv1', hlt, hb0⟩
    · obtain ⟨hb1, hba, -, he'⟩ := info15_plane ht' hk1 hk2
      have hlt : (m15.pt t').2.1 + (m15.pt t').1 < v := Classical.byContradiction fun hc =>
        hne (Emb.trans he.1 (Emb.trans (pth_le_V3 (by omega) (by omega) hk1) he'.2.1))
      refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
      rcases e : m15.pt t' with ⟨k', a', b'⟩
      rw [e] at hk1 hk2 hal hb1 hba hlt
      simp only at hk1 hk2 hal hb1 hba hlt
      have key : ∀ (X : Nat) (r : Option Nat), a' < X → MS.alive r b' → (k', a', b') ∈ tokRows k' X 1 (nP X r) := by
        intro X r hX hr
        rw [mem_tokRows]
        cases r with
        | none => simp only [nP]; exact ⟨trivial, by omega, by omega, by omega, by omega⟩
        | some r => simp only [nP]; simp only [MS.alive] at hr; exact ⟨trivial, by omega, by omega, by omega, by omega⟩
      rcases (by omega : k' = 1 ∨ k' = 2) with rfl | rfl
      · exact List.mem_append_right _ (List.mem_append_left _ (key _ _ (by omega) hal))
      · exact List.mem_append_left _ (key _ _ (by omega) hal)
    · obtain ⟨ha1', hb0', -, he'⟩ := info15_ray ht' h3
      have hlt : (m15.pt t').2.1 + 1 < v := Classical.byContradiction fun hc =>
        hne (Emb.trans he.1 (Emb.trans (pth_le_Rb (by omega) ha1') he'.2.1))
      refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ ?_))))
      rw [show raySurv15 s v = cutRay 3 (v - 1) by simp [raySurv15, hr]]
      rcases e : m15.pt t' with ⟨k', a', b'⟩
      rw [e] at h3 ha1' hb0' hlt
      simp only at h3 ha1' hb0' hlt
      exact mem_cutRay.mpr ⟨h3, ha1', by omega, hb0'⟩
  · generalize hN : M + s.extra.length = N at h1 h2
    have hvN : v ≤ N := by omega
    have s1 := surv_plane 1 v N s.r1 (by decide) (by omega) hvN h1
    have s2 := surv_plane 2 v N s.r2 (by decide) (by omega) hvN h2
    have hZ : N ≤ s.Zof N := s.le_Zof (by omega)
    have fg := fin3_gain s.r1 s.r2 (some 0) (s.Zof N)
    have g1 := gain_rows_mono 1 s.r1 hZ
    have g2 := gain_rows_mono 2 s.r2 hZ
    have g3 : run (rows 3 (some 0) (s.Zof N)) (s.Zof N) = s.Zof N := rfl
    have hry : (raySurv15 s v).length + s.kx.length + v + N ≤ 2 * s.Zof N := by
      unfold raySurv15 TS.Zof
      cases e : s.ray
      · rw [hray e]; simp only [Bool.false_eq_true, ite_false, List.length_nil]; omega
      · simp only [ite_true, length_cutRay]; omega
    have e1 : (pathPost s v).phi (M + 1) = s.extra.length + s.kx.length + (v - 1) +
        tsum (v - 2 - 1) (nP (v - 2) s.r2) + tsum (v - 1 - 1) (nP (v - 1) s.r1) + (raySurv15 s v).length := by
      have hf : ∀ Z, fin [(3, some 0), (2, some 0), (1, some 0)] Z = Z := fun Z => rfl
      simp only [pathPost, TS.phi, TS.F, TS.Zof, TS.pl, hf, Bool.false_eq_true, ite_false, Nat.one_mul,
        List.length_append, length_cutRay, length_tokRows, List.length_nil, Nat.add_zero]
      omega
    have e2 : s.phi M = 2 * fin s.pl (s.Zof N) - M := by simp [TS.phi, TS.F, hp, hN]
    rw [e1, e2]
    have : fin s.pl (s.Zof N) = fin [(3, some 0), (2, s.r2), (1, s.r1)] (s.Zof N) := rfl
    rw [this]
    rw [g3] at fg
    have := le_fin [(3, some 0), (2, s.r2), (1, s.r1)] (s.Zof N)
    omega

/-! ## Plane moves of the tie -/

theorem tsum_ge_first (m : Nat) : ∀ n, 1 ≤ n → m ≤ tsum m n
  | 0, h => absurd h (by decide)
  | 1, _ => by simp [tsum]
  | n + 2, _ => by have := tsum_ge_first m (n + 1) (by omega); simp only [tsum] at this ⊢; omega

theorem tok_P0 {x x' y : Nat} (h : 2 * (x - y) ≤ x' - y) (r : Option Nat) : 2 * tok x y r ≤ tok x' y r := by
  cases r with
  | none =>
    simp only [tok]
    exact Nat.le_trans (tsum_L1 h _) (Phase.tsum_mono_n _ (by omega))
  | some r => simp only [tok]; exact tsum_L1 h _

theorem tok_P1 {x x' y : Nat} (h : 2 * (x - y) + 1 ≤ x' - y) (r : Option Nat) (hal : MS.alive r y) :
    2 * tok x y r + 1 ≤ tok x' y r := by
  cases r with
  | none =>
    simp only [tok]
    rcases Nat.eq_zero_or_pos (x - y) with h0 | h0
    · rw [h0]; simp only [tsum, Nat.mul_zero, Nat.zero_add]
      exact Nat.le_trans (by omega) (tsum_ge_first _ _ (by omega))
    · exact Nat.le_trans (tsum_L2 h _ h0) (Phase.tsum_mono_n _ (by omega))
  | some r => simp only [MS.alive] at hal; simp only [tok]; exact tsum_L2 h _ (by omega)

theorem tok_Pm {x x' y : Nat} (h : 2 * (x - y) ≤ x' - y + 1) (r : Option Nat) : 2 * tok x y r ≤ tok x' y r + 1 := by
  cases r with
  | none =>
    simp only [tok]
    rcases Nat.eq_zero_or_pos (x - y) with h0 | h0
    · rw [h0]; simp [tsum]
    · exact Nat.le_trans (tsum_L0 h _) (by have := Phase.tsum_mono_n (x' - y) (show x - y ≤ x' - y by omega); omega)
  | some r => simp only [tok]; exact tsum_L0 h _

theorem length_tokRows_nT' (t x y : Nat) (r : Option Nat) : (tokRows t x y (nT x y r)).length = tok x y r := by
  rw [length_tokRows]; cases r <;> rfl

theorem oge_zero (r : Option Nat) : oge r (some 0) = true := by cases r <;> simp [oge]

theorem tok_zero (x y : Nat) (hy : 1 ≤ y) : tok x y (some 0) = 0 := by
  simp only [tok]; rw [show 0 + 1 - y = 0 by omega]; rfl

/-- The destroyed rows of a move in plane `k`, at limit `Z`. -/
theorem gain15 (k x y Z : Nat) (r1 r2 : Option Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hy : 1 ≤ y) (hxy : y ≤ x)
    (hlegal : k + x + y ≤ Z) (h1 : SOK 1 Z r1) (h2 : SOK 2 Z r2) (h12 : oge r1 r2 = true)
    (hal : MS.alive (if k = 1 then r1 else r2) y) :
    Z + 1 + ((hiP k r1 r2 (some 0)).map fun p => tok x y p.2).sum ≤
      run ((hiP k r1 r2 (some 0)).flatMap fun p => drows p.1 y p.2 Z) Z := by
  have h3 : SOK 3 Z (some 0) := by simp only [SOK]; omega
  have g : gainOK x y Z (hiP k r1 r2 (some 0)) = true := by
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · simp only [ite_true] at hal
      cases e : r1 with
      | none =>
        exact mi_B 1 x y Z none r2 (some 0) (by decide) (by decide) hy hxy hlegal trivial h2 h3 (oge_zero _) rfl
      | some rs =>
        rw [e] at hal h1 h12
        exact mi_A 1 x y Z (some rs) r2 (some 0) (by decide) (by decide) hy hxy hlegal h1 h2 h3 h12 (oge_zero _) rs rfl hal
    · simp only [show ¬ (2 = 1) by decide, ite_false] at hal
      cases e : r2 with
      | none =>
        exact mi_B 2 x y Z r1 none (some 0) (by decide) (by decide) hy hxy hlegal h1 trivial h3 (oge_zero _) rfl
      | some rs =>
        rw [e] at hal h2 h12
        exact mi_A 2 x y Z r1 (some rs) (some 0) (by decide) (by decide) hy hxy hlegal h1 h2 h3 h12 (oge_zero _) rs rfl hal
  simp only [gainOK, decide_eq_true_eq] at g
  exact g

theorem tok_eq (x y : Nat) (r : Option Nat) : tok x y r = tsum (x - y) (nT x y r) := by cases r <;> rfl

theorem hiP_toks (k X y : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hy : 1 ≤ y) (r1 r2 : Option Nat) :
    ((hiP k r1 r2 (some 0)).map fun p => tok X y p.2).sum = tok X y r2 + (if k = 1 then tok X y r1 else 0) := by
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> simp [hiP, tok_zero X y hy]

theorem pl_split15 (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (s : TS) :
    s.pl = hiP k s.r1 s.r2 (some 0) ++ loP k s.r1 s.r2 := by
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> rfl

theorem pl_cut15 (k y : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (r1 r2 : Option Nat) :
    [(3, some 0), (2, cutR k 2 y r2), (1, cutR k 1 y r1)] =
      ((hiP k r1 r2 (some 0)).map fun p => (p.1, cut y p.2)) ++ loP k r1 r2 := by
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> simp [hiP, loP, cutR, cut]

theorem nT_pos {x y : Nat} {r : Option Nat} (hal : MS.alive r y) (hxy : y < x ∨ r ≠ none) : 1 ≤ nT x y r := by
  cases r with
  | none => simp only [nT]; simp at hxy; omega
  | some r => simp only [MS.alive] at hal; simp only [nT]; omega

theorem step15_plane (A : Tree → Prop) (s : TS) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel15 A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (hk1 : 1 ≤ (m15.pt t).1)
    (hk2 : (m15.pt t).1 ≤ 2) (hal : MS.alive (s.rr (m15.pt t).1) (m15.pt t).2.2) :
    ∃ s' : TS, s'.Ok (M + 1 + s'.extra.length) ∧ Rel15 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨hy, hxy, hts, he⟩ := info15_plane hto hk1 hk2
  have hkill : isK (m15.pt t) ↔ isK ((m15.pt t).1, (m15.pt t).2.1, (m15.pt t).2.2) := Iff.rfl
  generalize hk : (m15.pt t).1 = k at hk1 hk2 hal hy hxy hts he hkill
  generalize hx : (m15.pt t).2.1 = x at hxy hts he hkill
  generalize hyy : (m15.pt t).2.2 = y at hy hxy hts hal he hkill
  obtain ⟨h1, h2, h12, hray, hkx⟩ := hok
  generalize hN : M + s.extra.length = N at h1 h2
  have hlegal : k + x + y ≤ N := by omega
  have halk : MS.alive (if k = 1 then s.r1 else s.r2) y := by
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> exact hal
  -- token lists
  let T2 := tokRows 2 x y (nT x y s.r2)
  let T1 := tokRows 1 x y (nT x y s.r1)
  let Tall := T2 ++ (if k = 1 then T1 else [])
  have hTall : Tall.length = ((hiP k s.r1 s.r2 (some 0)).map fun p => tok x y p.2).sum := by
    rw [hiP_toks k x y hk1 hk2 hy]
    simp only [Tall, T2, T1, List.length_append, length_tokRows_nT']
    split <;> simp [length_tokRows_nT']
  -- covering of the plane trees left by the move
  have cover : ∀ t', A t' → ¬ Emb t t' → 1 ≤ (m15.pt t').1 → (m15.pt t').1 ≤ 2 →
      MS.alive (s.rr (m15.pt t').1) (m15.pt t').2.2 →
      MS.alive (cutR k (m15.pt t').1 y (s.rr (m15.pt t').1)) (m15.pt t').2.2 ∨ m15.pt t' ∈ Tall := by
    intro t' h hne hk1' hk2' hal'
    obtain ⟨hb1, hba, -, he'⟩ := info15_plane (hrel.1 t' h) hk1' hk2'
    by_cases hkk : k ≤ (m15.pt t').1
    · by_cases hby : (m15.pt t').2.2 < y
      · left; unfold cutR; rw [ite_eq_left_iff.mpr (fun h => absurd hkk h)]; exact alive_cut hal' hby
      · right
        have hax : (m15.pt t').2.1 < x := Classical.byContradiction fun hc =>
          hne (Equiv.trans3 he he' (emb_build _ ⟨rfl, fun i => by
            match i with
            | 0 => simp; omega
            | 1 => simp; omega
            | 2 => simp; omega
            | i + 3 => simp⟩))
        rcases e : m15.pt t' with ⟨k', a', b'⟩
        rw [e] at hk1' hk2' hal' hb1 hba hax hby hkk
        simp only at hk1' hk2' hal' hb1 hba hax hby hkk
        have key : ∀ r : Option Nat, MS.alive r b' → (k', a', b') ∈ tokRows k' x y (nT x y r) := by
          intro r hr
          rw [mem_tokRows]
          cases r with
          | none => simp only [nT]; exact ⟨trivial, by omega, by omega, hba, hax⟩
          | some r => simp only [MS.alive] at hr; simp only [nT]; exact ⟨trivial, by omega, by omega, hba, hax⟩
        rcases (by omega : k' = 1 ∨ k' = 2) with rfl | rfl
        · have : k = 1 := by omega
          subst this
          exact List.mem_append_right _ (by simp only [ite_true]; exact key _ hal')
        · exact List.mem_append_left _ (key _ hal')
    · left; unfold cutR; rw [ite_eq_right_iff.mpr (fun h => absurd h hkk)]; exact hal'
  have hSOK : ∀ N', N ≤ N' → SOK 1 N' (cutR k 1 y s.r1) ∧ SOK 2 N' (cutR k 2 y s.r2) := fun N' hN' =>
    ⟨SOK_cutR h1 hN' (by omega), SOK_cutR h2 hN' (by omega)⟩
  have hoge : oge (cutR k 1 y s.r1) (cutR k 2 y s.r2) = true := by
    unfold cutR
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · simp only [Nat.le_refl, ite_true, show (1:Nat) ≤ 2 by decide]; exact oge_cut_cut y h12
    · simp only [show ¬ (2:Nat) ≤ 1 by decide, Nat.le_refl, ite_true, ite_false]; exact oge_cut_right y h12
  -- the plane-ordered value after the move, behind the limit Z
  have hvm : ∀ Z E, N ≤ Z → Z + E ≤ run ((hiP k s.r1 s.r2 (some 0)).flatMap fun p => drows p.1 y p.2 Z) Z →
      fin [(3, some 0), (2, cutR k 2 y s.r2), (1, cutR k 1 y s.r1)] (Z + E) ≤ fin s.pl Z := by
    intro Z E hZ hg
    rw [pl_cut15 k y hk1 hk2, pl_split15 k hk1 hk2]
    refine vmove_bound y hy _ _ Z E (hiP_ord k _ _ _) (fun p hp _ => ?_) hg
    have : p.1 ≤ 3 := by
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
        simp [hiP] at hp <;> rcases hp with rfl | rfl | rfl <;> simp_all
    omega
  have hZN : N ≤ s.Zof N := s.le_Zof (by omega)
  by_cases hcase : s.ray = false ∨ isK (k, x, y)
  · -- the ray (if any) dies: all killer tokens become ordinary
    refine ⟨⟨cutR k 1 y s.r1, cutR k 2 y s.r2, false, s.paths, s.extra ++ s.kx ++ Tall, []⟩, ?_,
      ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
    · have := hSOK (M + 1 + (s.extra ++ s.kx ++ Tall).length) (by simp only [List.length_append]; omega)
      exact ⟨this.1, this.2, hoge, fun _ => rfl, by simp⟩
    · rcases hrel.2 t' h with hx' | hk' | hp | ⟨hk1', hk2', hal'⟩ | ⟨hr, h3⟩
      · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ hx'))
      · exact Or.inl (List.mem_append_left _ (List.mem_append_right _ hk'))
      · exact Or.inr (Or.inr (Or.inl hp))
      · rcases cover t' h hne hk1' hk2' hal' with h' | h'
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hk1', hk2', ?_⟩)))
          show MS.alive (TS.rr ⟨_, _, _, _, _, _⟩ (m15.pt t').1) _
          rcases (by omega : (m15.pt t').1 = 1 ∨ (m15.pt t').1 = 2) with e | e <;> rw [e] at h' ⊢ <;> exact h'
        · exact Or.inl (List.mem_append_right _ h')
      · rcases hcase with hc | hc
        · rw [hc] at hr; simp at hr
        · exact absurd (killer_le_ray hto (hrel.1 t' h) (hkill.mpr hc) h3) hne
    · show TS.F _ (M + 1 + (s.extra ++ s.kx ++ Tall).length) - (M + 1) + 1 ≤ TS.F s (M + s.extra.length) - M
      rw [hN]
      have hg := gain15 k x y (s.Zof N) s.r1 s.r2 hk1 hk2 hy hxy (by omega) (SOK.mono h1 hZN) (SOK.mono h2 hZN)
        h12 halk
      rw [← hTall] at hg
      have hv := hvm (s.Zof N) (1 + Tall.length) hZN (by omega)
      have hz : TS.Zof ⟨cutR k 1 y s.r1, cutR k 2 y s.r2, false, s.paths, s.extra ++ s.kx ++ Tall, []⟩
          (M + 1 + (s.extra ++ s.kx ++ Tall).length) ≤ s.Zof N + (1 + Tall.length) := by
        unfold TS.Zof
        simp only [Bool.false_eq_true, ite_false, List.length_nil, Nat.add_zero, List.length_append]
        rcases hcase with hc | hc
        · rw [hc, hray hc]; simp; omega
        · split <;> omega
      have hm := fin_mono [(3, some 0), (2, cutR k 2 y s.r2), (1, cutR k 1 y s.r1)] hz
      unfold TS.F
      simp only [TS.pl]
      have := le_fin [(3, some 0), (2, cutR k 2 y s.r2), (1, cutR k 1 y s.r1)]
        (TS.Zof ⟨cutR k 1 y s.r1, cutR k 2 y s.r2, false, s.paths, s.extra ++ s.kx ++ Tall, []⟩
          (M + 1 + (s.extra ++ s.kx ++ Tall).length))
      have := TS.le_Zof ⟨cutR k 1 y s.r1, cutR k 2 y s.r2, false, s.paths, s.extra ++ s.kx ++ Tall, []⟩
        (show 4 ≤ M + 1 + (s.extra ++ s.kx ++ Tall).length by omega)
      simp only [TS.pl] at hv
      split <;> omega
  · -- the ray survives: killer tokens of row 1 go after the ray's phase
    have hr : s.ray = true := by
      cases e : s.ray
      · exact absurd (Or.inl rfl) (e ▸ hcase)
      · rfl
    have hnk : ¬ isK (k, x, y) := fun hc => hcase (Or.inr hc)
    have hxk : ¬ (k = 1 ∧ y = 1 ∧ x ≤ 2) ∧ ¬ (k = 2 ∧ y = 1 ∧ x = 1) := by
      refine ⟨fun ⟨a, b, c⟩ => hnk ?_, fun ⟨a, b, c⟩ => hnk ?_⟩
      · subst a b; rcases (by omega : x = 1 ∨ x = 2) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · subst a b c; exact Or.inr (Or.inr rfl)
    obtain ⟨κ2, hκ2⟩ : ∃ κ2, κ2 = if y = 1 ∧ 2 ≤ x ∧ 1 ≤ nT x 1 s.r2 then 1 else 0 := ⟨_, rfl⟩
    obtain ⟨κ1, hκ1⟩ : ∃ κ1, κ1 = if k = 1 ∧ y = 1 then 2 else 0 := ⟨_, rfl⟩
    -- the killer tokens are the first points of row 1
    have hT2 : κ2 ≤ T2.length ∧ ∀ p ∈ T2.take κ2, isK p := by
      by_cases hc : y = 1 ∧ 2 ≤ x ∧ 1 ≤ nT x 1 s.r2
      · rw [ite_eq_left hc] at hκ2
        obtain ⟨rfl, hx2, hn⟩ := hc
        subst hκ2
        refine ⟨?_, fun p hp => ?_⟩
        · simp only [T2, length_tokRows]; exact Nat.le_trans (by omega) (tsum_ge_first _ _ hn)
        · simp only [T2] at hp
          rw [tokRows_take 2 x 1 _ (by omega) hn] at hp
          obtain ⟨i, hi, rfl⟩ := mem_take_range hp
          obtain rfl : i = 0 := by omega
          exact Or.inr (Or.inr rfl)
      · rw [ite_eq_right hc] at hκ2; subst hκ2; simp
    have hT1 : k = 1 → κ1 ≤ T1.length ∧ ∀ p ∈ T1.take κ1, isK p := by
      intro hk1'
      by_cases hc : y = 1
      · subst hk1' hc
        rw [show κ1 = 2 by simp [hκ1]]
        have hx3 : 3 ≤ x := by have := hxk.1; omega
        have hn : 1 ≤ nT x 1 s.r1 := nT_pos (by simpa using halk) (Or.inl (by omega))
        refine ⟨?_, fun p hp => ?_⟩
        · simp only [T1, length_tokRows]; exact Nat.le_trans (by omega) (tsum_ge_first _ _ hn)
        · simp only [T1] at hp
          rw [tokRows_take 1 x 2 _ (by omega) hn] at hp
          obtain ⟨i, hi, rfl⟩ := mem_take_range hp
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · rw [show κ1 = 0 by simp [hκ1, hc]]; simp
    let ord := T2.drop κ2 ++ (if k = 1 then T1.drop κ1 else [])
    let kil := T2.take κ2 ++ (if k = 1 then T1.take κ1 else [])
    have hlens : ord.length + kil.length = Tall.length ∧
        kil.length = κ2 + (if k = 1 then κ1 else 0) := by
      simp only [ord, kil, Tall, List.length_append, List.length_drop, List.length_take]
      have := hT2.1
      by_cases hk1' : k = 1
      · have := (hT1 hk1').1; simp only [hk1', ite_true, List.length_drop, List.length_take]; omega
      · simp only [hk1', ite_false, List.length_nil]; omega
    have hkilK : ∀ p ∈ kil, isK p := by
      intro p hp
      simp only [kil, List.mem_append] at hp
      rcases hp with hp | hp
      · exact hT2.2 p hp
      · by_cases hk1' : k = 1
        · rw [ite_eq_left hk1'] at hp; exact (hT1 hk1').2 p hp
        · rw [ite_eq_right hk1'] at hp; simp at hp
    have hsplit : ∀ p ∈ Tall, p ∈ ord ∨ p ∈ kil := by
      intro p hp
      simp only [Tall, List.mem_append] at hp
      rcases hp with hp | hp
      · rw [← List.take_append_drop κ2 T2, List.mem_append] at hp
        rcases hp with h' | h'
        · exact Or.inr (List.mem_append_left _ h')
        · exact Or.inl (List.mem_append_left _ h')
      · by_cases hk1' : k = 1
        · rw [ite_eq_left hk1'] at hp
          rw [← List.take_append_drop κ1 T1, List.mem_append] at hp
          rcases hp with h' | h'
          · exact Or.inr (List.mem_append_right _ (by rw [ite_eq_left hk1']; exact h'))
          · exact Or.inl (List.mem_append_right _ (by rw [ite_eq_left hk1']; exact h'))
        · rw [ite_eq_right hk1'] at hp; simp at hp
    refine ⟨⟨cutR k 1 y s.r1, cutR k 2 y s.r2, true, s.paths, s.extra ++ ord, s.kx ++ kil⟩, ?_,
      ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
    · have := hSOK (M + 1 + (s.extra ++ ord).length) (by simp only [List.length_append]; omega)
      refine ⟨this.1, this.2, hoge, fun h => absurd h (by simp), fun p hp => ?_⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact hkx p hp
      · exact hkilK p hp
    · rcases hrel.2 t' h with hx' | hk' | hp | ⟨hk1', hk2', hal'⟩ | ⟨-, h3⟩
      · exact Or.inl (List.mem_append_left _ hx')
      · exact Or.inr (Or.inl (List.mem_append_left _ hk'))
      · exact Or.inr (Or.inr (Or.inl hp))
      · rcases cover t' h hne hk1' hk2' hal' with h' | h'
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hk1', hk2', ?_⟩)))
          show MS.alive (TS.rr ⟨_, _, _, _, _, _⟩ (m15.pt t').1) _
          rcases (by omega : (m15.pt t').1 = 1 ∨ (m15.pt t').1 = 2) with e | e <;> rw [e] at h' ⊢ <;> exact h'
        · rcases hsplit _ h' with h'' | h''
          · exact Or.inl (List.mem_append_right _ h'')
          · exact Or.inr (Or.inl (List.mem_append_right _ h''))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h3⟩)))
    · -- the hypothetical move at the doubled limit pays twice the ordinary tokens plus the killers
      show TS.F _ (M + 1 + (s.extra ++ ord).length) - (M + 1) + 1 ≤ TS.F s (M + s.extra.length) - M
      rw [hN]
      generalize hZ : s.Zof N = Z at hZN
      have hZv : Z = 2 * N - 4 + s.kx.length := by rw [← hZ]; unfold TS.Zof; rw [hr]; rfl
      generalize hx' : Z - k - y = x'
      have hA : 2 * (x - y) + 2 * y + k ≤ x' - y + 4 := by omega
      have hyx' : y ≤ x' := by have := hxk; omega
      have hg := gain15 k x' y Z s.r1 s.r2 hk1 hk2 hy hyx' (by omega) (SOK.mono h1 hZN) (SOK.mono h2 hZN)
        h12 halk
      rw [hiP_toks k x' y hk1 hk2 hy] at hg
      have hT := hTall
      rw [hiP_toks k x y hk1 hk2 hy] at hT
      -- 1 + 2 K ≤ K' + κ
      have hineq : 1 + 2 * (tok x y s.r2 + (if k = 1 then tok x y s.r1 else 0)) ≤
          tok x' y s.r2 + (if k = 1 then tok x' y s.r1 else 0) + (κ2 + (if k = 1 then κ1 else 0)) := by
        rcases (by omega : 2 ≤ y ∨ (y = 1 ∧ k = 2) ∨ (y = 1 ∧ k = 1)) with hy2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
          · have p1 := tok_P1 (x := x) (x' := x') (y := y) (by omega) s.r1 (by simpa using halk)
            have p2 := tok_P0 (x := x) (x' := x') (y := y) (by omega) s.r2
            simp only [ite_true]; omega
          · have p2 := tok_P1 (x := x) (x' := x') (y := y) (by omega) s.r2 (by simpa using halk)
            simp only [show ¬ (2 = 1) by decide, ite_false]; omega
        · have p2 := tok_P0 (x := x) (x' := x') (y := 1) (by omega) s.r2
          have hn := nT_pos (x := x) (by simpa using halk) (Or.inl (by have := hxk.2; omega))
          rw [ite_eq_left ⟨rfl, by have := hxk.2; omega, hn⟩] at hκ2
          simp only [show ¬ (2 = 1) by decide, ite_false]; omega
        · have p1 := tok_Pm (x := x) (x' := x') (y := 1) (by omega) s.r1
          have p2 := tok_Pm (x := x) (x' := x') (y := 1) (by omega) s.r2
          rw [show κ1 = 2 by simp [hκ1]]
          simp only [ite_true]
          by_cases hc : 1 ≤ nT x 1 s.r2
          · rw [ite_eq_left ⟨rfl, by have := hxk.1; omega, hc⟩] at hκ2; omega
          · have : tok x 1 s.r2 = 0 := by rw [tok_eq, show nT x 1 s.r2 = 0 by omega]; rfl
            omega
      have hv := hvm Z (1 + (tok x' y s.r2 + (if k = 1 then tok x' y s.r1 else 0))) hZN (by omega)
      have hz : TS.Zof ⟨cutR k 1 y s.r1, cutR k 2 y s.r2, true, s.paths, s.extra ++ ord, s.kx ++ kil⟩
          (M + 1 + (s.extra ++ ord).length) ≤ Z + (1 + (tok x' y s.r2 + (if k = 1 then tok x' y s.r1 else 0))) := by
        unfold TS.Zof
        simp only [ite_true, List.length_append]
        rw [hZv]
        omega
      have hm := fin_mono [(3, some 0), (2, cutR k 2 y s.r2), (1, cutR k 1 y s.r1)] hz
      unfold TS.F
      simp only [TS.pl]
      rw [hZ]
      have := le_fin [(3, some 0), (2, cutR k 2 y s.r2), (1, cutR k 1 y s.r1)]
        (TS.Zof ⟨cutR k 1 y s.r1, cutR k 2 y s.r2, true, s.paths, s.extra ++ ord, s.kx ++ kil⟩
          (M + 1 + (s.extra ++ ord).length))
      have := TS.le_Zof ⟨cutR k 1 y s.r1, cutR k 2 y s.r2, true, s.paths, s.extra ++ ord, s.kx ++ kil⟩
        (show 4 ≤ M + 1 + (s.extra ++ ord).length by omega)
      simp only [TS.pl] at hv
      split <;> omega

theorem step15 (A : Tree → Prop) (s : TS) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel15 A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) :
    ∃ s' : TS, s'.Ok (M + 1 + s'.extra.length) ∧ Rel15 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  rcases hrel.2 t ht with hx | hk | ⟨hp, h0⟩ | ⟨hk1, hk2, hal⟩ | ⟨hr, h3⟩
  · exact step15_tok A s M hM hok hrel t ht hx
  · exact step15_killer A s M hM hok hrel t ht hk
  · exact step15_path A s M hM hok hrel t ht hsz hp h0
  · exact step15_plane A s M hM hok hrel t ht hsz hk1 hk2 hal
  · exact step15_ray A s M hM hok hrel t ht hsz hr h3

def init15 : TS := ⟨none, none, true, true, [(4, 0, 0)], []⟩

theorem init15_val : init15.phi 7 = restBound := by native_decide

theorem bound15 (seq : List Tree) (h : Continues o15 seq) : seq.length - 3 ≤ restBound := by
  rw [← init15_val]
  suffices key : ∀ n k (s : TS), seq.length - k = n → 3 ≤ k → s.Ok (k + 4 + s.extra.length) →
      Rel15 (AliveAt o15 seq k) s → seq.length - k ≤ s.phi (k + 4) by
    refine key _ 3 _ rfl (Nat.le_refl _) ⟨trivial, trivial, rfl, fun h => absurd h (by decide), by simp [init15]⟩
      ⟨fun t ht => ht.1, fun t ht => ?_⟩
    rcases info15 ht.1 with ⟨h0, -⟩ | ⟨hk1, hk2, -⟩ | ⟨h3, -⟩ | h4
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h0⟩))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hk1, hk2, ?_⟩)))
      show MS.alive (init15.rr _) _
      rcases (by omega : (m15.pt t).1 = 1 ∨ (m15.pt t).1 = 2) with e | e <;> rw [e] <;> trivial
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h3⟩)))
    · exact Or.inl (by rw [h4]; simp [init15])
  intro n
  induction n with
  | zero => intro k s hn _ _ _; omega
  | succ n ih =>
    intro k s hn hk hok hrel
    have hks : k < seq.length := by omega
    have hA : AliveAt o15 seq k seq[k] :=
      ⟨fun x hx => h.2.2 x hx k hks hk, fun j hj h3 hjk => h.2.1 j k hjk hks h3⟩
    have hsz : seq[k].size ≤ k + 4 := h.1 k hks hk
    obtain ⟨s', hok', hrel', hphi⟩ := step15 (AliveAt o15 seq k) s (k + 4) (by omega) hok hrel seq[k] hA hsz
    have hrel'' : Rel15 (AliveAt o15 seq (k + 1)) s' :=
      ⟨fun t ht => ht.1, fun t ht => hrel'.2 t ⟨⟨ht.1, fun j hj h3 hjk => ht.2 j hj h3 (by omega)⟩,
        ht.2 k hks hk (by omega)⟩⟩
    have e : k + 4 + 1 = k + 1 + 4 := by omega
    rw [e] at hphi hok'
    have := ih (k + 1) s' (by omega) (by omega) hok' hrel''
    omega
