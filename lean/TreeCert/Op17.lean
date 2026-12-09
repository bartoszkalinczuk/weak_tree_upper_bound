import TreeCert.Op12

/-!
# Opening #17 (`(()()())`, `(((()())))`, `((()())(()))`): Giroux's planes with a third family

The trees left are the paths, planes 1 and 2, and `F(p,q)` (a root with a leaf and a child branching
into legs `p ≥ q`), which behaves as plane 3 except that paths kill it one vertex later (`d3 = 1`).
-/

open Tree Phase MP

def o17 : List Tree := openings97.getD 17 []

def B17 : List Box :=
  [⟨.leaf, [0], [0]⟩, ⟨.bin .leaf .leaf, [0, 0, 0], [1, 2]⟩, ⟨.bin .leaf .leaf, [1, 0, 0], [1, 2]⟩,
    ⟨.bin (.bin .leaf .leaf) .leaf, [0, 0, 0, 0, 0], [2, 3]⟩]

theorem hB17 : pruneBoxes (genBoxes o17 6 7) = B17 := by native_decide
theorem hT17 : T1s ∈ o17 := by native_decide
theorem hdead17 : deadAt o17 7 = true := by native_decide
theorem hcov17 : skelCovered o17 6 7 B17 = true := by native_decide
theorem hwf17 : B17.all (Box.wf 6) = true := by native_decide

noncomputable def m17 : Model o17 := skelModel o17 hT17 6 7 (by decide) B17 hdead17 hcov17 hwf17

def F3 (a b : Nat) : Tree := build (.bin (.bin .leaf .leaf) .leaf) [0, 0, a - 1, b - 1, 0]

theorem F3_eq (a b : Nat) : F3 a b = node [node [pth (a - 1), pth (b - 1)], node []] := by
  unfold F3
  rw [show [0, 0, a - 1, b - 1, 0] = 0 :: ([0, a - 1, b - 1] ++ [0]) from rfl, build_bin _ _ _ _ _ rfl,
    show [0, a - 1, b - 1] = 0 :: ([a - 1] ++ [b - 1]) from rfl, build_bin _ _ _ _ _ rfl]
  simp [build, chainU, chainU_leaf]
  rfl

theorem V3_eq (k a b : Nat) : V3 k a b = chainU (k - 1) (node [pth (a - 1), pth (b - 1)]) := by
  unfold V3
  rw [show [k - 1, a - 1, b - 1] = (k - 1) :: ([a - 1] ++ [b - 1]) from rfl, build_bin _ _ _ _ _ rfl]
  simp [build, chainU_leaf]

theorem fspec_F : (⟨.bin (.bin .leaf .leaf) .leaf, [0, 0, 0, 0, 0], [2, 3]⟩ : Box).fspec = ⟨.tri, 3⟩ := rfl

theorem emb_left {x y z : Tree} (h : Emb z x) : Emb (node [z]) (node [x, y]) :=
  Emb.root (as := [z]) (bs := [x, y]) (fun _ => ⟨0, by simp⟩)
    (fun i j _ => by match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl)
    fun i => by match i with | ⟨0, _⟩ => exact h

theorem info17 {t : Tree} (ht : Alive o17 t) :
    ((m17.pt t).1 = 0 ∧ 1 ≤ (m17.pt t).2.1 ∧ Equiv t (pth ((m17.pt t).2.1 - 1)) ∧ t.size = (m17.pt t).2.1 ∧
      (m17.pt t).2.2 = 0) ∨
    (1 ≤ (m17.pt t).1 ∧ (m17.pt t).1 ≤ 2 ∧ 1 ≤ (m17.pt t).2.2 ∧ (m17.pt t).2.2 ≤ (m17.pt t).2.1 ∧
      t.size = (m17.pt t).1 + (m17.pt t).2.1 + (m17.pt t).2.2 ∧
      Equiv t (V3 (m17.pt t).1 (m17.pt t).2.1 (m17.pt t).2.2)) ∨
    ((m17.pt t).1 = 3 ∧ 1 ≤ (m17.pt t).2.2 ∧ (m17.pt t).2.2 ≤ (m17.pt t).2.1 ∧
      t.size = 3 + (m17.pt t).2.1 + (m17.pt t).2.2 ∧ Equiv t (F3 (m17.pt t).2.1 (m17.pt t).2.2)) := by
  obtain ⟨b, k, s, ks, h⟩ := skInfo hT17 (by decide : 1 ≤ 7) hdead17 hcov17 hwf17 ht
  have hin := m17.in_fam t ht
  have hpt : m17.pt t = skPt 6 B17 t := rfl
  have hk4 : k < 4 := h.hk
  have hb := h.hb
  rw [hpt] at hin ⊢
  have hfst := skPt_fst h
  have hfam : m17.fams.getD (skPt 6 B17 t).1 dfltFam = b.fspec := by
    show (B17.map Box.fspec).getD _ dfltFam = _
    rw [hfst, fams_getD h.hk, hb]
  rw [hfam] at hin
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · left
    have hp := skel_path_info (C := 6) (boxes := B17) (pk := 0) (by decide) rfl rfl h hfst
    have hbv : b = ⟨.leaf, [0], [0]⟩ := by rw [← hb]; rfl
    subst hbv
    simp only [Box.fspec, Box.off, InFam, List.length_singleton, Shape.nv] at hin
    exact ⟨hfst, hin.1, hp, by simpa using hin.2.2, hin.2.1⟩
  rotate_right
  · right; right
    have hbv : b = ⟨.bin (.bin .leaf .leaf) .leaf, [0, 0, 0, 0, 0], [2, 3]⟩ := by rw [← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, k3, k4, rfl⟩ : ∃ k0 k1 k2 k3 k4, ks = [k0, k1, k2, k3, k4] := by
      match ks, hlen with | [k0, k1, k2, k3, k4], _ => exact ⟨k0, k1, k2, k3, k4, rfl⟩
    have h0 := h.agree 0 (by simp)
    have h1 := h.agree 1 (by simp)
    have h4 := h.agree 4 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h4
    subst h0 h1 h4
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hfst ⊢
    rw [fspec_F] at hin
    simp only [InFam, List.getD_cons_zero, List.getD_cons_succ] at hin ⊢
    refine ⟨trivial, by omega, by omega, by omega, ?_⟩
    have he := h.equiv
    unfold F3
    rw [show k2 + 1 - 1 = k2 by omega, show k3 + 1 - 1 = k3 by omega]
    exact he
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
    have hb0 : b0 + 1 = (skPt 6 B17 t).1 := by
      rw [hfst]; have := congrArg Box.base hb; simp [B17] at this; omega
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

theorem le3_17 {t : Tree} (ht : Alive o17 t) : (m17.pt t).1 ≤ 3 := by
  rcases info17 ht with h | h | h <;> omega

theorem V1_le {a b a' b' : Nat} (ha : a ≤ a') (hb : b ≤ b') :
    Emb (node [pth (a - 1), pth (b - 1)]) (node [pth (a' - 1), pth (b' - 1)]) := by
  have := emb_build (.bin .leaf .leaf) (ks := [0, a - 1, b - 1]) (ks' := [0, a' - 1, b' - 1])
    ⟨rfl, fun i => by match i with
      | 0 => simp
      | 1 => simp; omega
      | 2 => simp; omega
      | i + 3 => simp⟩
  have e := V3_eq 1 a b
  have e' := V3_eq 1 a' b'
  unfold V3 at e e'
  simp only [Nat.sub_self, chainU] at e e'
  rwa [e, e'] at this

noncomputable def pm17 : PM o17 where
  m := m17
  np := 3
  hnp := Or.inr rfl
  ray := false
  d3 := 1
  hd3 := ⟨by decide, fun _ => rfl⟩
  info t ht := by
    rcases info17 ht with ⟨h0, h1, -, h3, h4⟩ | ⟨h0, h1, h2, h3, h4, -⟩ | ⟨h0, h1, h2, h3, -⟩
    · exact Or.inl ⟨h0, h1, h3, h4⟩
    · exact Or.inr (Or.inl ⟨h0, by omega, h2, h3, h4⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega, h1, h2, by omega⟩)
  cross t t' ht ht' h1 h2 h3 h4 h5 := by
    rcases info17 ht with ⟨h0, -⟩ | ⟨hk1, hk2, -, -, -, he⟩ | ⟨hk, -, -, -, he⟩
    · omega
    · rcases info17 ht' with ⟨h0', -⟩ | ⟨-, -, -, -, -, he'⟩ | ⟨hk', -, -, -, he'⟩
      · omega
      · refine Equiv.trans3 he he' (emb_build _ ⟨rfl, fun i => ?_⟩)
        match i with
        | 0 => simp; omega
        | 1 => simp; omega
        | 2 => simp; omega
        | i + 3 => simp
      · refine Equiv.trans3 he he' ?_
        rw [V3_eq, F3_eq]
        rcases (by omega : (m17.pt t).1 = 1 ∨ (m17.pt t).1 = 2) with e | e
        · rw [e]; exact Emb.child (by simp) (V1_le h4 h5)
        · rw [e]; exact emb_left (V1_le h4 h5)
    · rcases info17 ht' with ⟨h0', -⟩ | ⟨-, hk2', -⟩ | ⟨-, -, -, -, he'⟩
      · omega
      · omega
      · refine Equiv.trans3 he he' (emb_build _ ⟨rfl, fun i => ?_⟩)
        match i with
        | 0 | 1 => simp
        | 2 => simp; omega
        | 3 => simp; omega
        | i + 4 => simp
  pkill t t' ht ht' h0 h1 h2 hv := by
    rcases info17 ht with ⟨-, hv1, he, -⟩ | ⟨h1', -⟩ | ⟨h1', -⟩
    rotate_left
    · omega
    · omega
    rcases info17 ht' with ⟨h0', -⟩ | ⟨hk1, hk2, -, -, -, he'⟩ | ⟨hk3, -, -, -, he'⟩
    · omega
    · have hv' : (m17.pt t).2.1 ≤ (m17.pt t').1 + (m17.pt t').2.1 := by
        rw [ite_eq_right (by omega)] at hv; omega
      have hr := emb_pth_root (.bin .leaf .leaf) [(m17.pt t').1 - 1, (m17.pt t').2.1 - 1, (m17.pt t').2.2 - 1]
        rfl 1 (by decide) (by decide)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hr
      exact Emb.trans he.1 (Emb.trans (emb_pth (by omega)) (Emb.trans hr he'.2.1))
    · rw [ite_eq_left hk3] at hv
      refine Emb.trans he.1 (Emb.trans (emb_pth (k' := (m17.pt t').2.1 + 1) (by omega)) (Emb.trans ?_ he'.2.1))
      rw [F3_eq]
      have ha1 : 1 ≤ (m17.pt t').2.1 := by
        rcases info17 ht' with h | h | h <;> omega
      refine emb_left ?_
      obtain ⟨c, hc⟩ : ∃ c, (m17.pt t').2.1 = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos ha1).symm⟩
      rw [hc, show c + 1 - 1 = c by omega]
      exact emb_left (Emb.refl _)
  ppath t t' ht ht' h0 h0' hv := by
    rcases info17 ht with ⟨-, hv1, he, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    rotate_left
    · omega
    · omega
    rcases info17 ht' with ⟨-, hv1', he', -⟩ | ⟨h1', -⟩ | ⟨h1', -⟩
    rotate_left
    · omega
    · omega
    exact Emb.trans he.1 (Emb.trans (emb_pth (by omega)) he'.2.1)
  rkill t t' _ ht' _ hk _ := absurd hk (by have := le3_17 ht'; omega)
  rord t t' ht _ hk _ _ := absurd hk (by have := le3_17 ht; omega)

theorem bound17 (seq : List Tree) (h : Continues o17 seq) : seq.length - 3 ≤ restBound := by
  rw [← init13_val]
  refine pm_bound pm17 init13 ⟨trivial, trivial, trivial, rfl, rfl, fun h => absurd h (by decide)⟩ rfl
    (fun t ht => ?_) seq h
  rcases info17 ht with ⟨h0, -⟩ | ⟨hk1, hk3, -⟩ | ⟨hk, -⟩
  · exact Or.inr (Or.inl ⟨rfl, h0⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨hk1, by show (m17.pt t).1 ≤ 3; omega, ?_⟩))
    show MS.alive (init13.rr _) _
    unfold init13 MS.rr; split <;> trivial
  · refine Or.inr (Or.inr (Or.inl ⟨by show 1 ≤ (m17.pt t).1; omega, by show (m17.pt t).1 ≤ 3; omega, ?_⟩))
    show MS.alive (init13.rr _) _
    unfold init13 MS.rr; split <;> trivial
