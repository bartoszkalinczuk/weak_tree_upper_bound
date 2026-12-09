import TreeCert.GameYC

/-!
# Openings #0, #1, #3: the two-quadrant models

`Y(a, b) = V(a; b, 1)` (`Q3`), and `C(u, w)` is one of three trees with five chains; `Y`'s first move
cuts `C` (`cut*` lemmas). For #3 both quadrants use swapped coordinates.
-/

open Tree Phase MP

theorem chainU_pth : ∀ k m, chainU k (pth m) = pth (k + m)
  | 0, m => by simp [chainU]
  | k + 1, m => by rw [chainU, chainU_pth k m, show k + 1 + m = (k + m) + 1 by omega]; rfl

theorem sh5_eq (k0 k1 k2 : Nat) :
    build sh5 [k0, k1, k2, 0, 0] = chainU k0 (node [chainU k1 (node [pth k2, pth 0]), pth 0]) := by
  unfold sh5
  rw [show [k0, k1, k2, 0, 0] = k0 :: ([k1, k2, 0] ++ [0]) from rfl, build_bin _ _ _ _ _ rfl,
    show [k1, k2, 0] = k1 :: ([k2] ++ [0]) from rfl, build_bin _ _ _ _ _ rfl]
  simp [build, chainU, chainU_leaf]

theorem Q3_eq (a b : Nat) : Q3 a b = chainU (a - 1) (node [pth (b - 1), pth 0]) := by
  unfold Q3
  rw [show [a - 1, b - 1, 0] = (a - 1) :: ([b - 1] ++ [0]) from rfl, build_bin _ _ _ _ _ rfl]
  simp [build, chainU, chainU_leaf]

theorem pth_le_node2 {k : Nat} {y : Tree} : Emb (pth (k + 1)) (node [pth k, y]) := emb_pth_left (Emb.refl _)

/-- `pth w` embeds into `chainU (w - 1) (node [pth 0, pth 0])`. -/
theorem pth_le_chain2 {w : Nat} (hw : 1 ≤ w) : Emb (pth w) (chainU (w - 1) (node [pth 0, pth 0])) := by
  have : pth w = chainU (w - 1) (pth 1) := by rw [chainU_pth]; congr 1; omega
  rw [this]
  exact emb_chainU_mono (emb_pth_left (Emb.refl _)) (Nat.le_refl _)

def C0 (u w : Nat) : Tree := build sh5 [u - 1, w - 1, 0, 0, 0]
def C1 (u w : Nat) : Tree := build sh5 [u - 1, 0, w - 1, 0, 0]
def C3 (u w : Nat) : Tree := build sh5 [0, u - 1, w - 1, 0, 0]

theorem cut0 {a b u w : Nat} (hb : 1 ≤ b) (hw : 1 ≤ w) (ha : a ≤ u) (hbw : b ≤ w + 1) : Emb (Q3 a b) (C0 u w) := by
  rw [Q3_eq, C0, sh5_eq]
  refine emb_chainU_mono ?_ (by omega)
  refine Emb.root (as := [_, _]) (bs := [_, _]) id (fun _ _ h => h) fun i => ?_
  match i with
  | ⟨0, _⟩ => exact Emb.trans (emb_pth (by omega : b - 1 ≤ w)) (pth_le_chain2 hw)
  | ⟨1, _⟩ => exact Emb.refl _

theorem cut1 {a b u w : Nat} (hb : 1 ≤ b) (hw : 1 ≤ w) (ha : a ≤ u) (hbw : b ≤ w + 1) : Emb (Q3 a b) (C1 u w) := by
  rw [Q3_eq, C1, sh5_eq]
  simp only [chainU]
  refine emb_chainU_mono ?_ (by omega)
  refine Emb.root (as := [_, _]) (bs := [_, _]) id (fun _ _ h => h) fun i => ?_
  match i with
  | ⟨0, _⟩ =>
    refine Emb.trans (emb_pth (by omega : b - 1 ≤ (w - 1) + 1)) pth_le_node2
  | ⟨1, _⟩ => exact Emb.refl _

theorem cut3 {a b u w : Nat} (ha1 : 1 ≤ a) (hu : 1 ≤ u) (hbw : b ≤ w) (hau : a ≤ u + 1) :
    Emb (Q3 a b) (C3 u w) := by
  rw [Q3_eq, C3, sh5_eq]
  simp only [chainU]
  have hX : Emb (node [pth (b - 1), pth 0]) (node [pth (w - 1), pth 0]) :=
    Emb.root (as := [_, _]) (bs := [_, _]) id (fun _ _ h => h) fun i => by
      match i with
      | ⟨0, _⟩ => exact emb_pth (by omega)
      | ⟨1, _⟩ => exact Emb.refl _
  rcases (by omega : a - 1 = 0 ∨ 1 ≤ a - 1) with h | h
  · rw [h]; simp only [chainU]
    exact Emb.child (c := chainU (u - 1) (node [pth (w - 1), pth 0])) (by simp) (emb_chainU_mono hX (Nat.zero_le _))
  · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 1 := ⟨a - 2, by omega⟩
    rw [hk, chainU]
    exact emb_left (emb_chainU_mono hX (by omega))

theorem pth_le_C0 {v u w : Nat} (hv : v ≤ u + w + 1) (hu : 1 ≤ u) (hw : 1 ≤ w) : Emb (pth (v - 1)) (C0 u w) := by
  rw [C0, sh5_eq]
  refine Emb.trans (emb_pth (k' := (u - 1) + (w + 1)) (by omega)) ?_
  rw [← chainU_pth]
  exact emb_chainU_mono (emb_pth_left (pth_le_chain2 hw)) (Nat.le_refl _)

theorem pth_le_C1 {v u w : Nat} (hv : v ≤ u + w + 1) (hu : 1 ≤ u) (hw : 1 ≤ w) : Emb (pth (v - 1)) (C1 u w) := by
  rw [C1, sh5_eq]
  simp only [chainU]
  refine Emb.trans (emb_pth (k' := (u - 1) + (w - 1 + 2)) (by omega)) ?_
  rw [← chainU_pth]
  exact emb_chainU_mono (emb_pth_left pth_le_node2) (Nat.le_refl _)

theorem pth_le_C3 {v u w : Nat} (hv : v ≤ u + w + 1) (hu : 1 ≤ u) (hw : 1 ≤ w) : Emb (pth (v - 1)) (C3 u w) := by
  rw [C3, sh5_eq]
  simp only [chainU]
  refine Emb.trans (emb_pth (k' := ((u - 1) + (w - 1 + 1)) + 1) (by omega)) ?_
  refine emb_pth_left ?_
  rw [← chainU_pth]
  exact emb_chainU_mono pth_le_node2 (Nat.le_refl _)

/-! ## Opening #0 -/

def o0 : List Tree := openings97.getD 0 []

def B0 : List Box :=
  [⟨.leaf, [0], [0]⟩, ⟨.bin .leaf .leaf, [0, 0, 0], [0, 1]⟩, ⟨sh5, [0, 0, 0, 0, 0], [0, 1]⟩]

theorem hB0 : pruneBoxes (genBoxes o0 6 7) = B0 := by native_decide
theorem hT0 : T1s ∈ o0 := by native_decide
theorem hdead0 : deadAt o0 7 = true := by native_decide
theorem hcov0 : skelCovered o0 6 7 B0 = true := by native_decide
theorem hwf0 : B0.all (Box.wf 6) = true := by native_decide

noncomputable def k0 : Model o0 := skelModel o0 hT0 6 7 (by decide) B0 hdead0 hcov0 hwf0

theorem info0 {t : Tree} (ht : Alive o0 t) :
    ((k0.pt t).1 = 0 ∧ 1 ≤ (k0.pt t).2.1 ∧ Equiv t (pth ((k0.pt t).2.1 - 1)) ∧ t.size = (k0.pt t).2.1 ∧
      (k0.pt t).2.2 = 0) ∨
    ((k0.pt t).1 = 1 ∧ 1 ≤ (k0.pt t).2.1 ∧ 1 ≤ (k0.pt t).2.2 ∧
      t.size = 1 + (k0.pt t).2.1 + (k0.pt t).2.2 ∧ Equiv t (Q3 (k0.pt t).2.1 (k0.pt t).2.2)) ∨
    ((k0.pt t).1 = 2 ∧ 1 ≤ (k0.pt t).2.1 ∧ 1 ≤ (k0.pt t).2.2 ∧
      t.size = 3 + (k0.pt t).2.1 + (k0.pt t).2.2 ∧ Equiv t (C0 (k0.pt t).2.1 (k0.pt t).2.2)) := by
  obtain ⟨b, k, s, ks, h⟩ := skInfo hT0 (by decide : 1 ≤ 7) hdead0 hcov0 hwf0 ht
  have hin := k0.in_fam t ht
  have hpt : k0.pt t = skPt 6 B0 t := rfl
  have hk3 : k < 3 := h.hk
  have hb := h.hb
  rw [hpt] at hin ⊢
  have hfst := skPt_fst h
  have hfam : k0.fams.getD (skPt 6 B0 t).1 dfltFam = b.fspec := by
    show (B0.map Box.fspec).getD _ dfltFam = _
    rw [hfst, fams_getD h.hk, hb]
  rw [hfam] at hin
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · left
    have hp := skel_path_info (C := 6) (boxes := B0) (pk := 0) (by decide) rfl rfl h hfst
    have hbv : b = ⟨.leaf, [0], [0]⟩ := by rw [← hb]; rfl
    subst hbv
    simp only [Box.fspec, Box.off, InFam, List.length_singleton, Shape.nv] at hin
    exact ⟨hfst, hin.1, hp, by simpa using hin.2.2, hin.2.1⟩
  · right; left
    have hbv : b = ⟨.bin .leaf .leaf, [0, 0, 0], [0, 1]⟩ := by rw [← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, rfl⟩ : ∃ k0 k1 k2, ks = [k0, k1, k2] := by
      match ks, hlen with | [k0, k1, k2], _ => exact ⟨k0, k1, k2, rfl⟩
    have h2 := h.agree 2 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h2
    subst h2
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hfst ⊢
    have hfs : (⟨.bin .leaf .leaf, [0, 0, 0], [0, 1]⟩ : Box).fspec = ⟨.quad, 1⟩ := rfl
    rw [hfs] at hin
    simp only [InFam, List.getD_cons_zero, List.getD_cons_succ] at hin hfst ⊢
    refine ⟨trivial, by omega, by omega, by omega, ?_⟩
    have he := h.equiv
    unfold Q3
    rw [show k0 + 1 - 1 = k0 by omega, show k1 + 1 - 1 = k1 by omega]
    exact he
  · right; right
    have hbv : b = ⟨sh5, [0, 0, 0, 0, 0], [0, 1]⟩ := by rw [← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, k3, k4, rfl⟩ : ∃ k0 k1 k2 k3 k4, ks = [k0, k1, k2, k3, k4] := by
      match ks, hlen with | [k0, k1, k2, k3, k4], _ => exact ⟨k0, k1, k2, k3, k4, rfl⟩
    have hA := h.agree 2 (by simp)
    have h3 := h.agree 3 (by simp)
    have h4 := h.agree 4 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hA h3 h4
    subst hA h3 h4
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hfst ⊢
    have hfs : (⟨sh5, [0, 0, 0, 0, 0], [0, 1]⟩ : Box).fspec = ⟨.quad, 3⟩ := rfl
    rw [hfs] at hin
    simp only [InFam, List.getD_cons_zero, List.getD_cons_succ] at hin hfst ⊢
    refine ⟨trivial, by omega, by omega, by omega, ?_⟩
    have he := h.equiv
    unfold C0
    rw [show k0 + 1 - 1 = k0 by omega, show k1 + 1 - 1 = k1 by omega]
    exact he

/-! ## Opening #1 -/

def o1 : List Tree := openings97.getD 1 []

def B1 : List Box :=
  [⟨.leaf, [0], [0]⟩, ⟨.bin .leaf .leaf, [0, 0, 0], [0, 1]⟩, ⟨sh5, [0, 0, 0, 0, 0], [0, 2]⟩]

theorem hB1 : pruneBoxes (genBoxes o1 6 7) = B1 := by native_decide
theorem hT1 : T1s ∈ o1 := by native_decide
theorem hdead1 : deadAt o1 7 = true := by native_decide
theorem hcov1 : skelCovered o1 6 7 B1 = true := by native_decide
theorem hwf1 : B1.all (Box.wf 6) = true := by native_decide

noncomputable def k1 : Model o1 := skelModel o1 hT1 6 7 (by decide) B1 hdead1 hcov1 hwf1

theorem info1 {t : Tree} (ht : Alive o1 t) :
    ((k1.pt t).1 = 0 ∧ 1 ≤ (k1.pt t).2.1 ∧ Equiv t (pth ((k1.pt t).2.1 - 1)) ∧ t.size = (k1.pt t).2.1 ∧
      (k1.pt t).2.2 = 0) ∨
    ((k1.pt t).1 = 1 ∧ 1 ≤ (k1.pt t).2.1 ∧ 1 ≤ (k1.pt t).2.2 ∧
      t.size = 1 + (k1.pt t).2.1 + (k1.pt t).2.2 ∧ Equiv t (Q3 (k1.pt t).2.1 (k1.pt t).2.2)) ∨
    ((k1.pt t).1 = 2 ∧ 1 ≤ (k1.pt t).2.1 ∧ 1 ≤ (k1.pt t).2.2 ∧
      t.size = 3 + (k1.pt t).2.1 + (k1.pt t).2.2 ∧ Equiv t (C1 (k1.pt t).2.1 (k1.pt t).2.2)) := by
  obtain ⟨b, k, s, ks, h⟩ := skInfo hT1 (by decide : 1 ≤ 7) hdead1 hcov1 hwf1 ht
  have hin := k1.in_fam t ht
  have hpt : k1.pt t = skPt 6 B1 t := rfl
  have hk3 : k < 3 := h.hk
  have hb := h.hb
  rw [hpt] at hin ⊢
  have hfst := skPt_fst h
  have hfam : k1.fams.getD (skPt 6 B1 t).1 dfltFam = b.fspec := by
    show (B1.map Box.fspec).getD _ dfltFam = _
    rw [hfst, fams_getD h.hk, hb]
  rw [hfam] at hin
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · left
    have hp := skel_path_info (C := 6) (boxes := B1) (pk := 0) (by decide) rfl rfl h hfst
    have hbv : b = ⟨.leaf, [0], [0]⟩ := by rw [← hb]; rfl
    subst hbv
    simp only [Box.fspec, Box.off, InFam, List.length_singleton, Shape.nv] at hin
    exact ⟨hfst, hin.1, hp, by simpa using hin.2.2, hin.2.1⟩
  · right; left
    have hbv : b = ⟨.bin .leaf .leaf, [0, 0, 0], [0, 1]⟩ := by rw [← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, rfl⟩ : ∃ k0 k1 k2, ks = [k0, k1, k2] := by
      match ks, hlen with | [k0, k1, k2], _ => exact ⟨k0, k1, k2, rfl⟩
    have h2 := h.agree 2 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h2
    subst h2
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hfst ⊢
    have hfs : (⟨.bin .leaf .leaf, [0, 0, 0], [0, 1]⟩ : Box).fspec = ⟨.quad, 1⟩ := rfl
    rw [hfs] at hin
    simp only [InFam, List.getD_cons_zero, List.getD_cons_succ] at hin hfst ⊢
    refine ⟨trivial, by omega, by omega, by omega, ?_⟩
    have he := h.equiv
    unfold Q3
    rw [show k0 + 1 - 1 = k0 by omega, show k1 + 1 - 1 = k1 by omega]
    exact he
  · right; right
    have hbv : b = ⟨sh5, [0, 0, 0, 0, 0], [0, 2]⟩ := by rw [← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, k3, k4, rfl⟩ : ∃ k0 k1 k2 k3 k4, ks = [k0, k1, k2, k3, k4] := by
      match ks, hlen with | [k0, k1, k2, k3, k4], _ => exact ⟨k0, k1, k2, k3, k4, rfl⟩
    have hA := h.agree 1 (by simp)
    have h3 := h.agree 3 (by simp)
    have h4 := h.agree 4 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hA h3 h4
    subst hA h3 h4
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hfst ⊢
    have hfs : (⟨sh5, [0, 0, 0, 0, 0], [0, 2]⟩ : Box).fspec = ⟨.quad, 3⟩ := rfl
    rw [hfs] at hin
    simp only [InFam, List.getD_cons_zero, List.getD_cons_succ] at hin hfst ⊢
    refine ⟨trivial, by omega, by omega, by omega, ?_⟩
    have he := h.equiv
    unfold C1
    rw [show k0 + 1 - 1 = k0 by omega, show k2 + 1 - 1 = k2 by omega]
    exact he

/-! ## Opening #3 -/

def o3 : List Tree := openings97.getD 3 []

def B3 : List Box :=
  [⟨.leaf, [0], [0]⟩, ⟨.bin .leaf .leaf, [0, 0, 0], [0, 1]⟩, ⟨sh5, [0, 0, 0, 0, 0], [1, 2]⟩]

theorem hB3 : pruneBoxes (genBoxes o3 6 7) = B3 := by native_decide
theorem hT3 : T1s ∈ o3 := by native_decide
theorem hdead3 : deadAt o3 7 = true := by native_decide
theorem hcov3 : skelCovered o3 6 7 B3 = true := by native_decide
theorem hwf3 : B3.all (Box.wf 6) = true := by native_decide

noncomputable def k3 : Model o3 := skelModel o3 hT3 6 7 (by decide) B3 hdead3 hcov3 hwf3

theorem info3 {t : Tree} (ht : Alive o3 t) :
    ((k3.pt t).1 = 0 ∧ 1 ≤ (k3.pt t).2.1 ∧ Equiv t (pth ((k3.pt t).2.1 - 1)) ∧ t.size = (k3.pt t).2.1 ∧
      (k3.pt t).2.2 = 0) ∨
    ((k3.pt t).1 = 1 ∧ 1 ≤ (k3.pt t).2.1 ∧ 1 ≤ (k3.pt t).2.2 ∧
      t.size = 1 + (k3.pt t).2.1 + (k3.pt t).2.2 ∧ Equiv t (Q3 (k3.pt t).2.1 (k3.pt t).2.2)) ∨
    ((k3.pt t).1 = 2 ∧ 1 ≤ (k3.pt t).2.1 ∧ 1 ≤ (k3.pt t).2.2 ∧
      t.size = 3 + (k3.pt t).2.1 + (k3.pt t).2.2 ∧ Equiv t (C3 (k3.pt t).2.1 (k3.pt t).2.2)) := by
  obtain ⟨b, k, s, ks, h⟩ := skInfo hT3 (by decide : 1 ≤ 7) hdead3 hcov3 hwf3 ht
  have hin := k3.in_fam t ht
  have hpt : k3.pt t = skPt 6 B3 t := rfl
  have hk3 : k < 3 := h.hk
  have hb := h.hb
  rw [hpt] at hin ⊢
  have hfst := skPt_fst h
  have hfam : k3.fams.getD (skPt 6 B3 t).1 dfltFam = b.fspec := by
    show (B3.map Box.fspec).getD _ dfltFam = _
    rw [hfst, fams_getD h.hk, hb]
  rw [hfam] at hin
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · left
    have hp := skel_path_info (C := 6) (boxes := B3) (pk := 0) (by decide) rfl rfl h hfst
    have hbv : b = ⟨.leaf, [0], [0]⟩ := by rw [← hb]; rfl
    subst hbv
    simp only [Box.fspec, Box.off, InFam, List.length_singleton, Shape.nv] at hin
    exact ⟨hfst, hin.1, hp, by simpa using hin.2.2, hin.2.1⟩
  · right; left
    have hbv : b = ⟨.bin .leaf .leaf, [0, 0, 0], [0, 1]⟩ := by rw [← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, rfl⟩ : ∃ k0 k1 k2, ks = [k0, k1, k2] := by
      match ks, hlen with | [k0, k1, k2], _ => exact ⟨k0, k1, k2, rfl⟩
    have h2 := h.agree 2 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h2
    subst h2
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hfst ⊢
    have hfs : (⟨.bin .leaf .leaf, [0, 0, 0], [0, 1]⟩ : Box).fspec = ⟨.quad, 1⟩ := rfl
    rw [hfs] at hin
    simp only [InFam, List.getD_cons_zero, List.getD_cons_succ] at hin hfst ⊢
    refine ⟨trivial, by omega, by omega, by omega, ?_⟩
    have he := h.equiv
    unfold Q3
    rw [show k0 + 1 - 1 = k0 by omega, show k1 + 1 - 1 = k1 by omega]
    exact he
  · right; right
    have hbv : b = ⟨sh5, [0, 0, 0, 0, 0], [1, 2]⟩ := by rw [← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, k3, k4, rfl⟩ : ∃ k0 k1 k2 k3 k4, ks = [k0, k1, k2, k3, k4] := by
      match ks, hlen with | [k0, k1, k2, k3, k4], _ => exact ⟨k0, k1, k2, k3, k4, rfl⟩
    have hA := h.agree 0 (by simp)
    have h3 := h.agree 3 (by simp)
    have h4 := h.agree 4 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hA h3 h4
    subst hA h3 h4
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hfst ⊢
    have hfs : (⟨sh5, [0, 0, 0, 0, 0], [1, 2]⟩ : Box).fspec = ⟨.quad, 3⟩ := rfl
    rw [hfs] at hin
    simp only [InFam, List.getD_cons_zero, List.getD_cons_succ] at hin hfst ⊢
    refine ⟨trivial, by omega, by omega, by omega, ?_⟩
    have he := h.equiv
    unfold C3
    rw [show k1 + 1 - 1 = k1 by omega, show k2 + 1 - 1 = k2 by omega]
    exact he

theorem C0_le {u w u' w' : Nat} (hu : u ≤ u') (hw : w ≤ w') : Emb (C0 u w) (C0 u' w') := by
  unfold C0
  refine emb_build _ ⟨rfl, fun i => ?_⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 => simp <;> omega
  | i + 5 => simp

noncomputable def pm0 : YCM o0 where
  m := k0
  yq := fun p => (p.2.1, p.2.2)
  cq := fun p => (p.2.1, p.2.2)
  info := fun t ht => by
    rcases info0 ht with ⟨h0, h1, -, h3, h4⟩ | ⟨h0, h1, h2, h3, -⟩ | ⟨h0, h1, h2, h3, -⟩
    · exact Or.inl ⟨h0, h1, h3, h4⟩
    · exact Or.inr (Or.inl ⟨h0, by simp only; omega, by simp only; omega, by simp only; omega⟩)
    · exact Or.inr (Or.inr ⟨h0, by simp only; omega, by simp only; omega, by simp only; omega⟩)
  yord := fun t t' ht ht' h1 h1' ha hb => by
    rcases info0 ht with ⟨h, -⟩ | ⟨-, -, -, -, he⟩ | ⟨h, -⟩ <;> try omega
    rcases info0 ht' with ⟨h, -⟩ | ⟨-, -, -, -, he'⟩ | ⟨h, -⟩ <;> try omega
    simp only at ha hb
    exact Equiv.trans3 he he' (Q3_le (by omega) (by omega))
  cord := fun t t' ht ht' h1 h1' ha hb => by
    rcases info0 ht with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, he⟩ <;> try omega
    rcases info0 ht' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, he'⟩ <;> try omega
    simp only at ha hb
    exact Equiv.trans3 he he' (C0_le (by omega) (by omega))
  cut := fun t t' ht ht' h1 h2 ha hb => by
    rcases info0 ht with ⟨h, -⟩ | ⟨-, ya, yb, -, he⟩ | ⟨h, -⟩ <;> try omega
    rcases info0 ht' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, cu, cw, -, he'⟩ <;> try omega
    simp only at ha hb
    exact Equiv.trans3 he he' (cut0 yb cw ha hb)
  pY := fun t t' ht ht' h0 h1 hv => by
    rcases info0 ht with ⟨-, -, he, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
    rcases info0 ht' with ⟨h, -⟩ | ⟨-, ya, yb, -, he'⟩ | ⟨h, -⟩ <;> try omega
    simp only at hv
    exact Emb.trans he.1 (Emb.trans (pth_le_Q3 (by omega) ya yb) he'.2.1)
  pC := fun t t' ht ht' h0 h2 hv => by
    rcases info0 ht with ⟨-, -, he, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
    rcases info0 ht' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, cu, cw, -, he'⟩ <;> try omega
    simp only at hv
    exact Emb.trans he.1 (Emb.trans (pth_le_C0 (by omega) cu cw) he'.2.1)
  pp := fun t t' ht ht' h0 h0' hv => by
    rcases info0 ht with ⟨-, -, he, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
    rcases info0 ht' with ⟨-, -, he', -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
    exact Emb.trans he.1 (Emb.trans (emb_pth (by omega)) he'.2.1)

theorem bound0 (seq : List Tree) (h : Continues o0 seq) : seq.length - 3 ≤ restBound :=
  Nat.le_trans (pmY_bound pm0 seq h) initY_val

theorem C1_le {u w u' w' : Nat} (hu : u ≤ u') (hw : w ≤ w') : Emb (C1 u w) (C1 u' w') := by
  unfold C1
  refine emb_build _ ⟨rfl, fun i => ?_⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 => simp <;> omega
  | i + 5 => simp

noncomputable def pm1 : YCM o1 where
  m := k1
  yq := fun p => (p.2.1, p.2.2)
  cq := fun p => (p.2.1, p.2.2)
  info := fun t ht => by
    rcases info1 ht with ⟨h0, h1, -, h3, h4⟩ | ⟨h0, h1, h2, h3, -⟩ | ⟨h0, h1, h2, h3, -⟩
    · exact Or.inl ⟨h0, h1, h3, h4⟩
    · exact Or.inr (Or.inl ⟨h0, by simp only; omega, by simp only; omega, by simp only; omega⟩)
    · exact Or.inr (Or.inr ⟨h0, by simp only; omega, by simp only; omega, by simp only; omega⟩)
  yord := fun t t' ht ht' h1 h1' ha hb => by
    rcases info1 ht with ⟨h, -⟩ | ⟨-, -, -, -, he⟩ | ⟨h, -⟩ <;> try omega
    rcases info1 ht' with ⟨h, -⟩ | ⟨-, -, -, -, he'⟩ | ⟨h, -⟩ <;> try omega
    simp only at ha hb
    exact Equiv.trans3 he he' (Q3_le (by omega) (by omega))
  cord := fun t t' ht ht' h1 h1' ha hb => by
    rcases info1 ht with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, he⟩ <;> try omega
    rcases info1 ht' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, he'⟩ <;> try omega
    simp only at ha hb
    exact Equiv.trans3 he he' (C1_le (by omega) (by omega))
  cut := fun t t' ht ht' h1 h2 ha hb => by
    rcases info1 ht with ⟨h, -⟩ | ⟨-, ya, yb, -, he⟩ | ⟨h, -⟩ <;> try omega
    rcases info1 ht' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, cu, cw, -, he'⟩ <;> try omega
    simp only at ha hb
    exact Equiv.trans3 he he' (cut1 yb cw ha hb)
  pY := fun t t' ht ht' h0 h1 hv => by
    rcases info1 ht with ⟨-, -, he, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
    rcases info1 ht' with ⟨h, -⟩ | ⟨-, ya, yb, -, he'⟩ | ⟨h, -⟩ <;> try omega
    simp only at hv
    exact Emb.trans he.1 (Emb.trans (pth_le_Q3 (by omega) ya yb) he'.2.1)
  pC := fun t t' ht ht' h0 h2 hv => by
    rcases info1 ht with ⟨-, -, he, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
    rcases info1 ht' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, cu, cw, -, he'⟩ <;> try omega
    simp only at hv
    exact Emb.trans he.1 (Emb.trans (pth_le_C1 (by omega) cu cw) he'.2.1)
  pp := fun t t' ht ht' h0 h0' hv => by
    rcases info1 ht with ⟨-, -, he, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
    rcases info1 ht' with ⟨-, -, he', -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
    exact Emb.trans he.1 (Emb.trans (emb_pth (by omega)) he'.2.1)

theorem bound1 (seq : List Tree) (h : Continues o1 seq) : seq.length - 3 ≤ restBound :=
  Nat.le_trans (pmY_bound pm1 seq h) initY_val

theorem C3_le {u w u' w' : Nat} (hu : u ≤ u') (hw : w ≤ w') : Emb (C3 u w) (C3 u' w') := by
  unfold C3
  refine emb_build _ ⟨rfl, fun i => ?_⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 => simp <;> omega
  | i + 5 => simp

noncomputable def pm3 : YCM o3 where
  m := k3
  yq := fun p => (p.2.2, p.2.1)
  cq := fun p => (p.2.2, p.2.1)
  info := fun t ht => by
    rcases info3 ht with ⟨h0, h1, -, h3, h4⟩ | ⟨h0, h1, h2, h3, -⟩ | ⟨h0, h1, h2, h3, -⟩
    · exact Or.inl ⟨h0, h1, h3, h4⟩
    · exact Or.inr (Or.inl ⟨h0, by simp only; omega, by simp only; omega, by simp only; omega⟩)
    · exact Or.inr (Or.inr ⟨h0, by simp only; omega, by simp only; omega, by simp only; omega⟩)
  yord := fun t t' ht ht' h1 h1' ha hb => by
    rcases info3 ht with ⟨h, -⟩ | ⟨-, -, -, -, he⟩ | ⟨h, -⟩ <;> try omega
    rcases info3 ht' with ⟨h, -⟩ | ⟨-, -, -, -, he'⟩ | ⟨h, -⟩ <;> try omega
    simp only at ha hb
    exact Equiv.trans3 he he' (Q3_le (by omega) (by omega))
  cord := fun t t' ht ht' h1 h1' ha hb => by
    rcases info3 ht with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, he⟩ <;> try omega
    rcases info3 ht' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, he'⟩ <;> try omega
    simp only at ha hb
    exact Equiv.trans3 he he' (C3_le (by omega) (by omega))
  cut := fun t t' ht ht' h1 h2 ha hb => by
    rcases info3 ht with ⟨h, -⟩ | ⟨-, ya, yb, -, he⟩ | ⟨h, -⟩ <;> try omega
    rcases info3 ht' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, cu, cw, -, he'⟩ <;> try omega
    simp only at ha hb
    exact Equiv.trans3 he he' (cut3 ya cu ha hb)
  pY := fun t t' ht ht' h0 h1 hv => by
    rcases info3 ht with ⟨-, -, he, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
    rcases info3 ht' with ⟨h, -⟩ | ⟨-, ya, yb, -, he'⟩ | ⟨h, -⟩ <;> try omega
    simp only at hv
    exact Emb.trans he.1 (Emb.trans (pth_le_Q3 (by omega) ya yb) he'.2.1)
  pC := fun t t' ht ht' h0 h2 hv => by
    rcases info3 ht with ⟨-, -, he, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
    rcases info3 ht' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, cu, cw, -, he'⟩ <;> try omega
    simp only at hv
    exact Emb.trans he.1 (Emb.trans (pth_le_C3 (by omega) cu cw) he'.2.1)
  pp := fun t t' ht ht' h0 h0' hv => by
    rcases info3 ht with ⟨-, -, he, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
    rcases info3 ht' with ⟨-, -, he', -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
    exact Emb.trans he.1 (Emb.trans (emb_pth (by omega)) he'.2.1)

theorem bound3 (seq : List Tree) (h : Continues o3 seq) : seq.length - 3 ≤ restBound :=
  Nat.le_trans (pmY_bound pm3 seq h) initY_val
