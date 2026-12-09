import TreeCert.MainLine

/-!
# Opening #12 (third tree `V(3;2,1)`): planes 1, 2, the ray `V(s;1,1)` and the paths

The ray (offset 2) is played first by the potential; plane moves never need to kill it.
-/

open Tree Phase MP

def o12 : List Tree := openings97.getD 12 []

def B12 : List Box :=
  [⟨.leaf, [0], [0]⟩, ⟨.bin .leaf .leaf, [0, 0, 0], [1, 2]⟩, ⟨.bin .leaf .leaf, [1, 0, 0], [1, 2]⟩,
    ⟨.bin .leaf .leaf, [0, 0, 0], [0]⟩]

theorem hB12 : pruneBoxes (genBoxes o12 6 7) = B12 := by native_decide
theorem hT12 : T1s ∈ o12 := by native_decide
theorem hdead12 : deadAt o12 7 = true := by native_decide
theorem hcov12 : skelCovered o12 6 7 B12 = true := by native_decide
theorem hwf12 : B12.all (Box.wf 6) = true := by native_decide

noncomputable def m12 : Model o12 := skelModel o12 hT12 6 7 (by decide) B12 hdead12 hcov12 hwf12

def R3 (a : Nat) : Tree := build (.bin .leaf .leaf) [a - 1, 0, 0]

theorem fspec_R : (⟨.bin .leaf .leaf, [0, 0, 0], [0]⟩ : Box).fspec = ⟨.ray, 2⟩ := rfl

theorem info12 {t : Tree} (ht : Alive o12 t) :
    ((m12.pt t).1 = 0 ∧ 1 ≤ (m12.pt t).2.1 ∧ Equiv t (pth ((m12.pt t).2.1 - 1)) ∧ t.size = (m12.pt t).2.1 ∧
      (m12.pt t).2.2 = 0) ∨
    (1 ≤ (m12.pt t).1 ∧ (m12.pt t).1 ≤ 2 ∧ 1 ≤ (m12.pt t).2.2 ∧ (m12.pt t).2.2 ≤ (m12.pt t).2.1 ∧
      t.size = (m12.pt t).1 + (m12.pt t).2.1 + (m12.pt t).2.2 ∧
      Equiv t (V3 (m12.pt t).1 (m12.pt t).2.1 (m12.pt t).2.2)) ∨
    ((m12.pt t).1 = 3 ∧ 1 ≤ (m12.pt t).2.1 ∧ (m12.pt t).2.2 = 0 ∧ t.size = 2 + (m12.pt t).2.1 ∧
      Equiv t (R3 (m12.pt t).2.1)) := by
  obtain ⟨b, k, s, ks, h⟩ := skInfo hT12 (by decide : 1 ≤ 7) hdead12 hcov12 hwf12 ht
  have hin := m12.in_fam t ht
  have hpt : m12.pt t = skPt 6 B12 t := rfl
  have hk4 : k < 4 := h.hk
  have hb := h.hb
  rw [hpt] at hin ⊢
  have hfst := skPt_fst h
  have hfam : m12.fams.getD (skPt 6 B12 t).1 dfltFam = b.fspec := by
    show (B12.map Box.fspec).getD _ dfltFam = _
    rw [hfst, fams_getD h.hk, hb]
  rw [hfam] at hin
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · left
    have hp := skel_path_info (C := 6) (boxes := B12) (pk := 0) (by decide) rfl rfl h hfst
    have hbv : b = ⟨.leaf, [0], [0]⟩ := by rw [← hb]; rfl
    subst hbv
    simp only [Box.fspec, Box.off, InFam, List.length_singleton, Shape.nv] at hin
    exact ⟨hfst, hin.1, hp, by simpa using hin.2.2, hin.2.1⟩
  rotate_right
  · -- the ray
    right; right
    have hbv : b = ⟨.bin .leaf .leaf, [0, 0, 0], [0]⟩ := by rw [← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, rfl⟩ : ∃ k0 k1 k2, ks = [k0, k1, k2] := by
      match ks, hlen with | [k0, k1, k2], _ => exact ⟨k0, k1, k2, rfl⟩
    have h1 := h.agree 1 (by simp)
    have h2 := h.agree 2 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h1 h2
    subst h1 h2
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hfst ⊢
    rw [fspec_R] at hin
    simp only [InFam, List.getD_cons_zero] at hin ⊢
    refine ⟨trivial, by omega, trivial, by omega, ?_⟩
    have he := h.equiv
    unfold R3
    rw [show k0 + 1 - 1 = k0 by omega]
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
    have hb0 : b0 + 1 = (skPt 6 B12 t).1 := by
      rw [hfst]; have := congrArg Box.base hb; simp [B12] at this; omega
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

theorem le3_12 {t : Tree} (ht : Alive o12 t) : (m12.pt t).1 ≤ 3 := by
  rcases info12 ht with h | h | h <;> omega

noncomputable def pm12 : PM o12 where
  m := m12
  np := 2
  hnp := Or.inl rfl
  ray := true
  d3 := 0
  hd3 := ⟨by decide, fun h => absurd h (by decide)⟩
  info t ht := by
    rcases info12 ht with ⟨h0, h1, -, h3, h4⟩ | ⟨h0, h1, h2, h3, h4, -⟩ | ⟨h0, h1, h2, h3, -⟩
    · exact Or.inl ⟨h0, h1, h3, h4⟩
    · exact Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩)
    · exact Or.inr (Or.inr ⟨rfl, h0, h1, h2, h3⟩)
  cross t t' ht ht' h1 h2 h3 h4 h5 := by
    rcases info12 ht with ⟨h0, -⟩ | ⟨-, -, -, -, -, he⟩ | ⟨h0, -⟩
    · omega
    rotate_left
    · omega
    rcases info12 ht' with ⟨h0', -⟩ | ⟨-, -, -, -, -, he'⟩ | ⟨h0', -⟩
    · omega
    rotate_left
    · omega
    refine Equiv.trans3 he he' (emb_build _ ⟨rfl, fun i => ?_⟩)
    match i with
    | 0 => simp; omega
    | 1 => simp; omega
    | 2 => simp; omega
    | i + 3 => simp
  pkill t t' ht ht' h0 h1 h2 hv := by
    have hv : (m12.pt t).2.1 ≤ (m12.pt t').1 + (m12.pt t').2.1 := by split at hv <;> omega
    rcases info12 ht with ⟨-, hv1, he, -⟩ | ⟨h1', -⟩ | ⟨h1', -⟩
    rotate_left
    · omega
    · omega
    rcases info12 ht' with ⟨h0', -⟩ | ⟨-, -, -, -, -, he'⟩ | ⟨h0', -⟩
    · omega
    rotate_left
    · omega
    have hr := emb_pth_root (.bin .leaf .leaf) [(m12.pt t').1 - 1, (m12.pt t').2.1 - 1, (m12.pt t').2.2 - 1]
      rfl 1 (by decide) (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hr
    exact Emb.trans he.1 (Emb.trans (emb_pth (by omega)) (Emb.trans hr he'.2.1))
  ppath t t' ht ht' h0 h0' hv := by
    rcases info12 ht with ⟨-, hv1, he, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    rotate_left
    · omega
    · omega
    rcases info12 ht' with ⟨-, hv1', he', -⟩ | ⟨h1', -⟩ | ⟨h1', -⟩
    rotate_left
    · omega
    · omega
    exact Emb.trans he.1 (Emb.trans (emb_pth (by omega)) he'.2.1)
  rkill t t' ht ht' h0 hk hv := by
    rcases info12 ht with ⟨-, hv1, he, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    rotate_left
    · omega
    · omega
    rcases info12 ht' with ⟨h0', -⟩ | ⟨h1', h2', -⟩ | ⟨-, ha1, -, -, he'⟩
    · omega
    · omega
    have hr := emb_pth_root (.bin .leaf .leaf) [(m12.pt t').2.1 - 1, 0, 0] rfl 1 (by decide) (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hr
    exact Emb.trans he.1 (Emb.trans (emb_pth (by omega)) (Emb.trans hr he'.2.1))
  rord t t' ht ht' hk hk' ha := by
    refine m12.ord t t' ht ht' (by rw [hk, hk']) ?_
    rcases info12 ht with ⟨h0, -⟩ | ⟨h1, h2, -⟩ | ⟨-, -, hb0, -⟩
    · omega
    · omega
    rcases info12 ht' with ⟨h0', -⟩ | ⟨h1', h2', -⟩ | ⟨-, -, hb0', -⟩
    · omega
    · omega
    have hfam : m12.fams.getD (m12.pt t).1 dfltFam = ⟨.ray, 2⟩ := by
      show (B12.map Box.fspec).getD _ dfltFam = _
      rw [hk]; rfl
    rw [hfam]
    simp only [PtLe]
    exact ⟨ha, by omega⟩

def init12 : MS := ⟨none, none, some 0, true, true, []⟩

theorem init12_val : init12.phi 7 ≤ restBound := by native_decide

theorem bound12 (seq : List Tree) (h : Continues o12 seq) : seq.length - 3 ≤ restBound := by
  refine Nat.le_trans ?_ init12_val
  refine pm_bound pm12 init12 ⟨trivial, trivial, show 3 + 2 * 0 ≤ 7 by decide, rfl, rfl, fun _ => rfl⟩ rfl
    (fun t ht => ?_) seq h
  rcases info12 ht with ⟨h0, -⟩ | ⟨hk1, hk3, -⟩ | ⟨hk, -⟩
  · exact Or.inr (Or.inl ⟨rfl, h0⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨hk1, hk3, ?_⟩))
    show MS.alive (init12.rr _) _
    have e : (pm12.m.pt t).1 = (m12.pt t).1 := rfl
    rcases (by omega : (m12.pt t).1 = 1 ∨ (m12.pt t).1 = 2) with e' | e' <;> rw [e, e'] <;> trivial
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, hk⟩))
