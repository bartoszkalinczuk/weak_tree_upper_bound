import TreeCert.PlaneGame


/-!
# The main line (opening #13): three planes and the paths

After `(()()())`, `((()())())`, `V(4;1,1)` the trees left are the paths and the planes `V(t;a,b)`,
`t = 1, 2, 3` (`a ≥ b ≥ 1`, size `t + a + b`). The relaxed state keeps each plane as a strip or
full, the paths flag and a list of tokens; the potential is the plane-ordered value.
-/

open Tree Phase MP

def o13 : List Tree := openings97.getD 13 []

def B13 : List Box :=
  [⟨.leaf, [0], [0]⟩, ⟨.bin .leaf .leaf, [0, 0, 0], [1, 2]⟩, ⟨.bin .leaf .leaf, [1, 0, 0], [1, 2]⟩,
    ⟨.bin .leaf .leaf, [2, 0, 0], [1, 2]⟩]

theorem hB13 : pruneBoxes (genBoxes o13 6 7) = B13 := by native_decide
theorem hT13 : T1s ∈ o13 := by native_decide
theorem hdead13 : deadAt o13 7 = true := by native_decide
theorem hcov13 : skelCovered o13 6 7 B13 = true := by native_decide
theorem hwf13 : B13.all (Box.wf 6) = true := by native_decide

noncomputable def m13 : Model o13 := skelModel o13 hT13 6 7 (by decide) B13 hdead13 hcov13 hwf13

def V3 (k a b : Nat) : Tree := build (.bin .leaf .leaf) [k - 1, a - 1, b - 1]

theorem fspec_V (b0 : Nat) : (⟨.bin .leaf .leaf, [b0, 0, 0], [1, 2]⟩ : Box).fspec = ⟨.tri, b0 + 1⟩ := by
  have : (⟨.bin .leaf .leaf, [b0, 0, 0], [1, 2]⟩ : Box).isTri = true := rfl
  simp only [Box.fspec, List.length_cons, List.length_nil, this, ite_true, Box.off, Shape.nv, List.sum_cons,
    List.sum_nil]
  congr 1
  omega

/-- What an allowed tree of the main line is. -/
theorem info13 {t : Tree} (ht : Alive o13 t) :
    ((m13.pt t).1 = 0 ∧ 1 ≤ (m13.pt t).2.1 ∧ Equiv t (pth ((m13.pt t).2.1 - 1)) ∧ t.size = (m13.pt t).2.1 ∧
      (m13.pt t).2.2 = 0) ∨
    (1 ≤ (m13.pt t).1 ∧ (m13.pt t).1 ≤ 3 ∧ 1 ≤ (m13.pt t).2.2 ∧ (m13.pt t).2.2 ≤ (m13.pt t).2.1 ∧
      t.size = (m13.pt t).1 + (m13.pt t).2.1 + (m13.pt t).2.2 ∧
      Equiv t (V3 (m13.pt t).1 (m13.pt t).2.1 (m13.pt t).2.2)) := by
  obtain ⟨b, k, s, ks, h⟩ := skInfo hT13 (by decide : 1 ≤ 7) hdead13 hcov13 hwf13 ht
  have hin := m13.in_fam t ht
  have hpt : m13.pt t = skPt 6 B13 t := rfl
  have hk4 : k < 4 := h.hk
  have hb := h.hb
  rw [hpt] at hin ⊢
  have hfst := skPt_fst h
  have hfam : m13.fams.getD (skPt 6 B13 t).1 dfltFam = b.fspec := by
    show (B13.map Box.fspec).getD _ dfltFam = _
    rw [hfst, fams_getD h.hk, hb]
  rw [hfam] at hin
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · left
    have hp := skel_path_info (C := 6) (boxes := B13) (pk := 0) (by decide) rfl rfl h hfst
    have hbv : b = ⟨.leaf, [0], [0]⟩ := by rw [← hb]; rfl
    subst hbv
    simp only [Box.fspec, Box.off, InFam, List.length_singleton, Shape.nv] at hin
    exact ⟨hfst, hin.1, hp, by simpa using hin.2.2, hin.2.1⟩
  all_goals
    right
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
    have hb0 : b0 + 1 = (skPt 6 B13 t).1 := by
      rw [hfst]; have := congrArg Box.base hb; simp [B13] at this; omega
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

theorem cross13 {t t' : Tree} (ht : Alive o13 t) (ht' : Alive o13 t') (hk : 1 ≤ (m13.pt t).1)
    (hkk : (m13.pt t).1 ≤ (m13.pt t').1) (ha : (m13.pt t).2.1 ≤ (m13.pt t').2.1)
    (hb : (m13.pt t).2.2 ≤ (m13.pt t').2.2) : Emb t t' := by
  rcases info13 ht with ⟨h0, -⟩ | ⟨-, -, hb1, hba, -, he⟩
  · omega
  rcases info13 ht' with ⟨h0, -⟩ | ⟨-, -, hb1', hba', -, he'⟩
  · omega
  refine Equiv.trans3 he he' (emb_build _ ⟨rfl, fun i => ?_⟩)
  match i with
  | 0 => simp; omega
  | 1 => simp; omega
  | 2 => simp; omega
  | i + 3 => simp

theorem pkill13 {t t' : Tree} (ht : Alive o13 t) (ht' : Alive o13 t') (h0 : (m13.pt t).1 = 0)
    (hk : 1 ≤ (m13.pt t').1) (hv : (m13.pt t).2.1 ≤ (m13.pt t').1 + (m13.pt t').2.1) : Emb t t' := by
  rcases info13 ht with ⟨-, hv1, he, -⟩ | ⟨h1, -⟩
  · rcases info13 ht' with ⟨h0', -⟩ | ⟨-, -, -, -, -, he'⟩
    · omega
    have hr := emb_pth_root (.bin .leaf .leaf) [(m13.pt t').1 - 1, (m13.pt t').2.1 - 1, (m13.pt t').2.2 - 1]
      rfl 1 (by decide) (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hr
    exact Emb.trans he.1 (Emb.trans (emb_pth (by omega)) (Emb.trans hr he'.2.1))
  · omega

theorem path13 {t t' : Tree} (ht : Alive o13 t) (ht' : Alive o13 t') (h0 : (m13.pt t).1 = 0)
    (h0' : (m13.pt t').1 = 0) (hv : (m13.pt t).2.1 ≤ (m13.pt t').2.1) : Emb t t' := by
  rcases info13 ht with ⟨-, hv1, he, -⟩ | ⟨h1, -⟩
  · rcases info13 ht' with ⟨-, hv1', he', -⟩ | ⟨h1', -⟩
    · exact Emb.trans he.1 (Emb.trans (emb_pth (by omega)) he'.2.1)
    · omega
  · omega

/-! ## The bound -/

theorem le3 {t : Tree} (ht : Alive o13 t) : (m13.pt t).1 ≤ 3 := by
  rcases info13 ht with h | h <;> omega

noncomputable def pm13 : PM o13 where
  m := m13
  np := 3
  hnp := Or.inr rfl
  ray := false
  d3 := 0
  hd3 := ⟨by decide, fun h => absurd h (by decide)⟩
  info t ht := by
    rcases info13 ht with ⟨h0, h1, -, h3, h4⟩ | ⟨h0, h1, h2, h3, h4, -⟩
    · exact Or.inl ⟨h0, h1, h3, h4⟩
    · exact Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩)
  cross t t' ht ht' h1 h2 _ h4 h5 := cross13 ht ht' h1 h2 h4 h5
  pkill t t' ht ht' h0 h1 _ hv := pkill13 ht ht' h0 h1 (by split at hv <;> omega)
  ppath t t' ht ht' h0 h0' hv := path13 ht ht' h0 h0' hv
  rkill t t' _ ht' _ hk _ := absurd hk (by have := le3 ht'; omega)
  rord t t' ht _ hk _ _ := absurd hk (by have := le3 ht; omega)

def init13 : MS := ⟨none, none, none, true, false, []⟩

theorem init13_val : init13.phi 7 = restBound := by native_decide

theorem bound13 (seq : List Tree) (h : Continues o13 seq) : seq.length - 3 ≤ restBound := by
  rw [← init13_val]
  refine pm_bound pm13 init13 ⟨trivial, trivial, trivial, rfl, rfl, fun h => absurd h (by decide)⟩ rfl
    (fun t ht => ?_) seq h
  rcases info13 ht with ⟨h0, -⟩ | ⟨hk1, hk3, -⟩
  · exact Or.inr (Or.inl ⟨rfl, h0⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨hk1, hk3, ?_⟩))
    show MS.alive (init13.rr _) _
    unfold init13 MS.rr; split <;> trivial
