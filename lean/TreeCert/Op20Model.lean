import TreeCert.OpYC

/-!
# Opening #20 (`(((()())))`, `(((())(())))`): the model

Remaining families: the paths, plane 1 `V(1;x,y)`, the ray `R(x) = V(2;x,1)`, `F3(p,y)` (a root with a
leg of `y` vertices and a child branching into legs `p`, `1`) and `F4(p,r)` (a root with two children
branching into `(p,1)` and `(r,1)`).
-/

open Tree Phase MP

def o20 : List Tree := openings97.getD 20 []

def B20 : List Box :=
  [⟨.leaf, [0], [0]⟩, ⟨.bin .leaf .leaf, [0, 0, 0], [1, 2]⟩, ⟨.bin .leaf .leaf, [1, 0, 0], [1]⟩,
    ⟨sh5, [0, 0, 0, 0, 0], [2, 4]⟩, ⟨sh7, [0, 0, 0, 0, 0, 0, 0], [2, 5]⟩]

theorem hB20 : pruneBoxes (genBoxes o20 6 7) = B20 := by native_decide
theorem hT20 : T1s ∈ o20 := by native_decide
theorem hdead20 : deadAt o20 7 = true := by native_decide
theorem hcov20 : skelCovered o20 6 7 B20 = true := by native_decide
theorem hwf20 : B20.all (Box.wf 6) = true := by native_decide

noncomputable def k20 : Model o20 := skelModel o20 hT20 6 7 (by decide) B20 hdead20 hcov20 hwf20

def F3t (p y : Nat) : Tree := build sh5 [0, 0, p - 1, 0, y - 1]
def F4t (p r : Nat) : Tree := build sh7 [0, 0, p - 1, 0, 0, r - 1, 0]

theorem F3t_eq (p y : Nat) : F3t p y = node [node [pth (p - 1), pth 0], pth (y - 1)] := by
  unfold F3t sh5
  rw [show [0, 0, p - 1, 0, y - 1] = 0 :: ([0, p - 1, 0] ++ [y - 1]) from rfl, build_bin _ _ _ _ _ rfl,
    show [0, p - 1, 0] = 0 :: ([p - 1] ++ [0]) from rfl, build_bin _ _ _ _ _ rfl]
  simp [build, chainU, chainU_leaf]

theorem F4t_eq (p r : Nat) : F4t p r = node [node [pth (p - 1), pth 0], node [pth (r - 1), pth 0]] := by
  unfold F4t sh7
  rw [show [0, 0, p - 1, 0, 0, r - 1, 0] = 0 :: ([0, p - 1, 0] ++ [0, r - 1, 0]) from rfl, build_bin _ _ _ _ _ rfl,
    show [0, p - 1, 0] = 0 :: ([p - 1] ++ [0]) from rfl, build_bin _ _ _ _ _ rfl,
    show [0, r - 1, 0] = 0 :: ([r - 1] ++ [0]) from rfl, build_bin _ _ _ _ _ rfl]
  simp [build, chainU, chainU_leaf]

theorem R_eq (x : Nat) : Q3 2 x = node [node [pth (x - 1), pth 0]] := by
  rw [Q3_eq]; rfl

theorem V1_eq (x y : Nat) : V3 1 x y = node [pth (x - 1), pth (y - 1)] := by
  rw [V3_eq]; rfl

theorem F4t_swap (p r : Nat) : Equiv (F4t p r) (F4t r p) := by
  rw [F4t_eq, F4t_eq]
  exact equiv_of_perm (List.Perm.swap _ _ [])

theorem emb2 {a b c d : Tree} (h1 : Emb a c) (h2 : Emb b d) : Emb (node [a, b]) (node [c, d]) :=
  Emb.root (as := [a, b]) (bs := [c, d]) id (fun _ _ h => h) fun i => by
    match i with
    | ⟨0, _⟩ => exact h1
    | ⟨1, _⟩ => exact h2

theorem emb2x {a b c d : Tree} (h1 : Emb a d) (h2 : Emb b c) : Emb (node [a, b]) (node [c, d]) :=
  Emb.trans (emb2 h1 h2) (emb_of_perm (List.Perm.swap c d []))

theorem emb1 {a b : Tree} (h : Emb a b) : Emb (node [a]) (node [b]) :=
  Emb.root (as := [a]) (bs := [b]) id (fun _ _ h => h) fun i => by
    match i with
    | ⟨0, _⟩ => exact h

/-- The branch `node [pth (p - 1), pth 0]` contains the path with `p + 1` vertices. -/
theorem pth_le_br {k p : Nat} (hk : k ≤ p) (hp : 1 ≤ p) : Emb (pth k) (node [pth (p - 1), pth 0]) := by
  refine Emb.trans (emb_pth hk) ?_
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  exact pth_le_node2

theorem br_le {p p' : Nat} (h : p ≤ p') : Emb (node [pth (p - 1), pth 0]) (node [pth (p' - 1), pth 0]) :=
  emb2 (emb_pth (by omega)) (Emb.refl _)

/-! ### Kills -/

theorem F3_le_F3 {p y p' y' : Nat} (hp : p ≤ p') (hy : y ≤ y') : Emb (F3t p y) (F3t p' y') := by
  rw [F3t_eq, F3t_eq]; exact emb2 (br_le hp) (emb_pth (by omega))

theorem F3_le_F4 {p y p' r' : Nat} (hp1 : 1 ≤ p') (hr1 : 1 ≤ r')
    (h : (p ≤ p' ∧ y ≤ r' + 1) ∨ (p ≤ r' ∧ y ≤ p' + 1)) : Emb (F3t p y) (F4t p' r') := by
  rw [F3t_eq, F4t_eq]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact emb2 (br_le h1) (pth_le_br (by omega) hr1)
  · exact emb2x (br_le h1) (pth_le_br (by omega) hp1)

theorem F4_le_F4 {p r p' r' : Nat} (hp : p ≤ p') (hr : r ≤ r') : Emb (F4t p r) (F4t p' r') := by
  rw [F4t_eq, F4t_eq]; exact emb2 (br_le hp) (br_le hr)

theorem R_le_R {x x' : Nat} (h : x ≤ x') : Emb (Q3 2 x) (Q3 2 x') := by
  rw [R_eq, R_eq]; exact emb1 (br_le h)

theorem R_le_F3 {x p y : Nat} (h : x ≤ p) : Emb (Q3 2 x) (F3t p y) := by
  rw [R_eq, F3t_eq]; exact emb_left (br_le h)

theorem R_le_F4 {x p r : Nat} (h : x ≤ p) : Emb (Q3 2 x) (F4t p r) := by
  rw [R_eq, F4t_eq]; exact emb_left (br_le h)

theorem V1_le_V1 {x y x' y' : Nat} (hx : x ≤ x') (hy : y ≤ y') : Emb (V3 1 x y) (V3 1 x' y') := by
  rw [V1_eq, V1_eq]; exact emb2 (emb_pth (by omega)) (emb_pth (by omega))

theorem V1_le_F3 {x y p yy : Nat} (hp : 1 ≤ p)
    (h : (x ≤ p + 1 ∧ y ≤ yy) ∨ (y ≤ p + 1 ∧ x ≤ yy)) : Emb (V3 1 x y) (F3t p yy) := by
  rw [V1_eq, F3t_eq]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact emb2 (pth_le_br (by omega) hp) (emb_pth (by omega))
  · exact emb2x (emb_pth (by omega)) (pth_le_br (by omega) hp)

theorem V1_le_F4 {x y p r : Nat} (hp : 1 ≤ p) (hr : 1 ≤ r) (hx : x ≤ p + 1) (hy : y ≤ r + 1) :
    Emb (V3 1 x y) (F4t p r) := by
  rw [V1_eq, F4t_eq]; exact emb2 (pth_le_br (by omega) hp) (pth_le_br (by omega) hr)

theorem V1_le_R {x y x' : Nat} (hx : x ≤ x') (hy : y ≤ 1) : Emb (V3 1 x y) (Q3 2 x') := by
  rw [V1_eq, R_eq]
  refine Emb.child (c := node [pth (x' - 1), pth 0]) (by simp) (emb2 (emb_pth (by omega)) (emb_pth (by omega)))

theorem P_le_V1 {q x y : Nat} (hq : q ≤ 1 + x) (hx : 1 ≤ x) : Emb (pth (q - 1)) (V3 1 x y) := by
  rw [V1_eq]
  refine Emb.trans (emb_pth (k' := (x - 1) + 1) (by omega)) (emb_pth_left (Emb.refl _))

theorem P_le_F3 {q p y : Nat} (hp : 1 ≤ p) (hy : 1 ≤ y) (h : q ≤ 2 + p ∨ q ≤ 1 + y) : Emb (pth (q - 1)) (F3t p y) := by
  rw [F3t_eq]
  rcases h with h | h
  · exact Emb.trans (emb_pth (k' := p + 1) (by omega)) (emb_pth_left (pth_le_br (Nat.le_refl _) hp))
  · exact Emb.trans (emb_pth (k' := (y - 1) + 1) (by omega)) (emb_pth_right (Emb.refl _))

theorem P_le_F4 {q p r : Nat} (hp : 1 ≤ p) (hq : q ≤ 2 + p) : Emb (pth (q - 1)) (F4t p r) := by
  rw [F4t_eq]
  exact Emb.trans (emb_pth (k' := p + 1) (by omega)) (emb_pth_left (pth_le_br (Nat.le_refl _) hp))

theorem P_le_R {q x : Nat} (hx : 1 ≤ x) (hq : q ≤ 2 + x) : Emb (pth (q - 1)) (Q3 2 x) := by
  rw [R_eq]
  exact Emb.trans (emb_pth (k' := x + 1) (by omega)) (emb1 (pth_le_br (Nat.le_refl _) hx))

theorem info20 {t : Tree} (ht : Alive o20 t) :
    ((k20.pt t).1 = 0 ∧ 1 ≤ (k20.pt t).2.1 ∧ Equiv t (pth ((k20.pt t).2.1 - 1)) ∧ t.size = (k20.pt t).2.1 ∧
      (k20.pt t).2.2 = 0) ∨
    ((k20.pt t).1 = 1 ∧ 1 ≤ (k20.pt t).2.2 ∧ (k20.pt t).2.2 ≤ (k20.pt t).2.1 ∧
      t.size = 1 + (k20.pt t).2.1 + (k20.pt t).2.2 ∧ Equiv t (V3 1 (k20.pt t).2.1 (k20.pt t).2.2)) ∨
    ((k20.pt t).1 = 2 ∧ 1 ≤ (k20.pt t).2.1 ∧ (k20.pt t).2.2 = 0 ∧ t.size = 3 + (k20.pt t).2.1 ∧
      Equiv t (Q3 2 (k20.pt t).2.1)) ∨
    ((k20.pt t).1 = 3 ∧ 1 ≤ (k20.pt t).2.1 ∧ 1 ≤ (k20.pt t).2.2 ∧
      t.size = 3 + (k20.pt t).2.1 + (k20.pt t).2.2 ∧ Equiv t (F3t (k20.pt t).2.1 (k20.pt t).2.2)) ∨
    ((k20.pt t).1 = 4 ∧ 1 ≤ (k20.pt t).2.1 ∧ 1 ≤ (k20.pt t).2.2 ∧
      t.size = 5 + (k20.pt t).2.1 + (k20.pt t).2.2 ∧ Equiv t (F4t (k20.pt t).2.1 (k20.pt t).2.2)) := by
  obtain ⟨b, k, s, ks, h⟩ := skInfo hT20 (by decide : 1 ≤ 7) hdead20 hcov20 hwf20 ht
  have hin := k20.in_fam t ht
  have hpt : k20.pt t = skPt 6 B20 t := rfl
  have hk5 : k < 5 := h.hk
  have hb := h.hb
  rw [hpt] at hin ⊢
  have hfst := skPt_fst h
  have hfam : k20.fams.getD (skPt 6 B20 t).1 dfltFam = b.fspec := by
    show (B20.map Box.fspec).getD _ dfltFam = _
    rw [hfst, fams_getD h.hk, hb]
  rw [hfam] at hin
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
  · left
    have hp := skel_path_info (C := 6) (boxes := B20) (pk := 0) (by decide) rfl rfl h hfst
    have hbv : b = ⟨.leaf, [0], [0]⟩ := by rw [← hb]; rfl
    subst hbv
    simp only [Box.fspec, Box.off, InFam, List.length_singleton, Shape.nv] at hin
    exact ⟨hfst, hin.1, hp, by simpa using hin.2.2, hin.2.1⟩
  · right; left
    have hbv : b = ⟨.bin .leaf .leaf, [0, 0, 0], [1, 2]⟩ := by rw [← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, rfl⟩ : ∃ k0 k1 k2, ks = [k0, k1, k2] := by
      match ks, hlen with | [k0, k1, k2], _ => exact ⟨k0, k1, k2, rfl⟩
    have h0 := h.agree 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    subst h0
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin ⊢
    rw [fspec_V] at hin
    simp only [InFam, List.getD_cons_succ, List.getD_cons_zero] at hin ⊢
    refine ⟨trivial, by omega, by omega, by omega, ?_⟩
    have he := h.equiv
    unfold V3
    rw [show k1 + 1 - 1 = k1 by omega, show k2 + 1 - 1 = k2 by omega]
    exact he
  · right; right; left
    have hbv : b = ⟨.bin .leaf .leaf, [1, 0, 0], [1]⟩ := by rw [← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, rfl⟩ : ∃ k0 k1 k2, ks = [k0, k1, k2] := by
      match ks, hlen with | [k0, k1, k2], _ => exact ⟨k0, k1, k2, rfl⟩
    have h0 := h.agree 0 (by simp)
    have h2 := h.agree 2 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h2
    subst h0 h2
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hfst ⊢
    have hfs : (⟨.bin .leaf .leaf, [1, 0, 0], [1]⟩ : Box).fspec = ⟨.ray, 3⟩ := rfl
    rw [hfs] at hin
    simp only [InFam, List.getD_cons_zero, List.getD_cons_succ] at hin hfst ⊢
    refine ⟨trivial, by omega, trivial, by omega, ?_⟩
    have he := h.equiv
    unfold Q3
    rw [show k1 + 1 - 1 = k1 by omega]
    exact he
  · right; right; right; left
    have hbv : b = ⟨sh5, [0, 0, 0, 0, 0], [2, 4]⟩ := by rw [← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, k3, k4, rfl⟩ : ∃ k0 k1 k2 k3 k4, ks = [k0, k1, k2, k3, k4] := by
      match ks, hlen with | [k0, k1, k2, k3, k4], _ => exact ⟨k0, k1, k2, k3, k4, rfl⟩
    have h0 := h.agree 0 (by simp)
    have h1 := h.agree 1 (by simp)
    have h3 := h.agree 3 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h3
    subst h0 h1 h3
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hfst ⊢
    have hfs : (⟨sh5, [0, 0, 0, 0, 0], [2, 4]⟩ : Box).fspec = ⟨.quad, 3⟩ := rfl
    rw [hfs] at hin
    simp only [InFam, List.getD_cons_zero, List.getD_cons_succ] at hin hfst ⊢
    refine ⟨trivial, by omega, by omega, by omega, ?_⟩
    have he := h.equiv
    unfold F3t
    rw [show k2 + 1 - 1 = k2 by omega, show k4 + 1 - 1 = k4 by omega]
    exact he
  · right; right; right; right
    have hbv : b = ⟨sh7, [0, 0, 0, 0, 0, 0, 0], [2, 5]⟩ := by rw [← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, k3, k4, k5, k6, rfl⟩ : ∃ k0 k1 k2 k3 k4 k5 k6, ks = [k0, k1, k2, k3, k4, k5, k6] := by
      match ks, hlen with | [k0, k1, k2, k3, k4, k5, k6], _ => exact ⟨k0, k1, k2, k3, k4, k5, k6, rfl⟩
    have h0 := h.agree 0 (by simp)
    have h1 := h.agree 1 (by simp)
    have h3 := h.agree 3 (by simp)
    have h4 := h.agree 4 (by simp)
    have h6 := h.agree 6 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h3 h4 h6
    subst h0 h1 h3 h4 h6
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hfst ⊢
    have hfs : (⟨sh7, [0, 0, 0, 0, 0, 0, 0], [2, 5]⟩ : Box).fspec = ⟨.quad, 5⟩ := rfl
    rw [hfs] at hin
    simp only [InFam, List.getD_cons_zero, List.getD_cons_succ] at hin hfst ⊢
    refine ⟨trivial, by omega, by omega, by omega, ?_⟩
    have he := h.equiv
    unfold F4t
    rw [show k2 + 1 - 1 = k2 by omega, show k5 + 1 - 1 = k5 by omega]
    exact he
