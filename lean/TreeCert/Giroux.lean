import TreeCert.Lemma1
import TreeCert.Bridge

/-!
# Cases after Giroux's first two trees, via `model_bound`

`gShape t` picks (by choice) the path or `vee` that `t` is equivalent to (Lemma 1).
-/

open Tree

theorem codeP6_inj (s x y s' x' y' : Nat) (h1 : y < 4) (h2 : x < 4) (h3 : y' < 4) (h4 : x' < 4)
    (e : 16 * s + 4 * x + y = 16 * s' + 4 * x' + y') : s = s' ∧ x = x' ∧ y = y' := by
  have hy : y = (16 * s + 4 * x + y) % 4 := by omega
  have hy' : y' = (16 * s' + 4 * x' + y') % 4 := by omega
  have ey : y = y' := by rw [hy, hy', e]
  subst ey
  have hx : x = ((16 * s + 4 * x) / 4) % 4 := by omega
  have hx' : x' = ((16 * s' + 4 * x') / 4) % 4 := by omega
  have e2 : 16 * s + 4 * x = 16 * s' + 4 * x' := by omega
  have ex : x = x' := by rw [hx, hx', e2]
  subst ex
  omega

open Classical

noncomputable def gShape (t : Tree) : Sum Nat (Nat × Nat × Nat) :=
  if h : ∃ k, Equiv t (pth k) then Sum.inl (Classical.choose h)
  else if h2 : ∃ p : Nat × Nat × Nat, p.2.2 ≤ p.2.1 ∧ Equiv t (vee p.1 p.2.1 p.2.2) then
    Sum.inr (Classical.choose h2)
  else Sum.inl 0

theorem gShape_spec (t : Tree) (h1 : ¬ Emb T1 t) (h2 : ¬ Emb T2 t) :
    (∀ k, gShape t = Sum.inl k → Equiv t (pth k)) ∧
    (∀ s x y, gShape t = Sum.inr (s, x, y) → y ≤ x ∧ Equiv t (vee s x y)) := by
  unfold gShape
  by_cases hp : ∃ k, Equiv t (pth k)
  · rw [dite_eq_left_of_eq_true (eq_true hp)]
    refine ⟨fun k e => ?_, fun _ _ _ e => absurd e (by simp)⟩
    have hc := Classical.choose_spec hp
    rw [Sum.inl.inj e] at hc
    exact hc
  · rw [dite_eq_right_of_eq_false (eq_false hp)]
    have hv : ∃ p : Nat × Nat × Nat, p.2.2 ≤ p.2.1 ∧ Equiv t (vee p.1 p.2.1 p.2.2) := by
      rcases lemma1 t h1 h2 with hk | ⟨s, x, y, hxy, he⟩
      · exact absurd hk hp
      · exact ⟨(s, x, y), hxy, he⟩
    rw [dite_eq_left_of_eq_true (eq_true hv)]
    refine ⟨fun _ e => absurd e (by simp), fun s x y e => ?_⟩
    have hc := Classical.choose_spec hv
    rw [Sum.inr.inj e] at hc
    exact hc


/-! ## Third tree V(1;4,1): paths and six rays -/

def oV141 : List Tree := [T1, T2, vee 0 3 0]

/-- Ray index of the leg pair `(x, y)` (`y ≤ x ≤ 2`, zero-based legs). -/
def famIdx (x y : Nat) : Nat := 1 + (x * (x + 1) / 2 + y)

def famsV141 : List FSpec :=
  [⟨.ray, 0⟩, ⟨.ray, 2⟩, ⟨.ray, 3⟩, ⟨.ray, 4⟩, ⟨.ray, 4⟩, ⟨.ray, 5⟩, ⟨.ray, 6⟩]

noncomputable def ptV141 (t : Tree) : Pt :=
  match gShape t with
  | .inl k => (0, k + 1, 0)
  | .inr (s, x, y) => (famIdx x y, s + 1, 0)

theorem famsV141_get (x y : Nat) (hx : x ≤ 2) (hy : y ≤ x) :
    famsV141.getD (famIdx x y) dfltFam = ⟨.ray, x + y + 2⟩ := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl <;> first | omega | rfl

theorem famIdx_inj {x y x' y' : Nat} (hx : x ≤ 2) (hy : y ≤ x) (hx' : x' ≤ 2) (hy' : y' ≤ x')
    (e : famIdx x y = famIdx x' y') : x = x' ∧ y = y' := by
  unfold famIdx at e
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
    rcases (by omega : x' = 0 ∨ x' = 1 ∨ x' = 2) with rfl | rfl | rfl <;> simp at e <;> omega

theorem alive_V141 {t : Tree} (h : Alive oV141 t) : ¬ Emb T1 t ∧ ¬ Emb T2 t ∧ ¬ Emb (vee 0 3 0) t :=
  ⟨h _ (by simp [oV141]), h _ (by simp [oV141]), h _ (by simp [oV141])⟩

theorem shape_V141 {t : Tree} (h : Alive oV141 t) :
    (∃ k, gShape t = .inl k ∧ Equiv t (pth k)) ∨
    (∃ s x y, gShape t = .inr (s, x, y) ∧ y ≤ x ∧ x ≤ 2 ∧ Equiv t (vee s x y)) := by
  obtain ⟨h1, h2, h3⟩ := alive_V141 h
  obtain ⟨hl, hr⟩ := gShape_spec t h1 h2
  cases e : gShape t with
  | inl k => exact Or.inl ⟨k, rfl, hl k e⟩
  | inr p =>
    obtain ⟨s, x, y⟩ := p
    obtain ⟨hxy, he⟩ := hr s x y e
    refine Or.inr ⟨s, x, y, rfl, hxy, ?_, he⟩
    refine Classical.byContradiction fun hx => h3 (Emb.trans ?_ he.2.1)
    exact emb_vee (Nat.zero_le _) (by omega) (Nat.zero_le _)

noncomputable def modelV141 : Model oV141 where
  fams := famsV141
  pt := ptV141
  in_fam := by
    intro t ht
    rcases shape_V141 ht with ⟨k, e, he⟩ | ⟨s, x, y, e, hxy, hx, he⟩
    · simp only [ptV141, e]
      refine ⟨Nat.succ_pos k, rfl, ?_⟩
      show t.size = 0 + (k + 1)
      rw [he.2.2, size_pth]; omega
    · simp only [ptV141, e]
      rw [famsV141_get x y hx hxy]
      refine ⟨Nat.succ_pos s, rfl, ?_⟩
      show t.size = x + y + 2 + (s + 1)
      rw [he.2.2, size_vee]; omega
  ord := by
    intro t t' ht ht' hi hle
    rcases shape_V141 ht with ⟨k, e, he⟩ | ⟨s, x, y, e, hxy, hx, he⟩ <;>
      rcases shape_V141 ht' with ⟨k', e', he'⟩ | ⟨s', x', y', e', hxy', hx', he'⟩ <;>
      simp only [ptV141, e, e'] at hi hle
    · simp only [PtLe, famsV141, List.getD_cons_zero] at hle
      exact Equiv.trans3 he he' (emb_pth (by omega))
    · unfold famIdx at hi; omega
    · unfold famIdx at hi; omega
    · obtain ⟨rfl, rfl⟩ := famIdx_inj hx hxy hx' hxy' hi
      rw [famsV141_get x y hx hxy] at hle
      simp only [PtLe] at hle
      exact Equiv.trans3 he he' (emb_vee (by omega) (Nat.le_refl _) (Nat.le_refl _))

theorem phiV141 : (initSt famsV141).phi 7 ≤ restBound := by native_decide

theorem bound_V141 (seq : List Tree) (h : Continues oV141 seq) : seq.length - 3 ≤ restBound :=
  Nat.le_trans (model_bound modelV141 seq h) phiV141

/-! ## Third tree P6 = pth 5: everything left is finite -/

theorem emb_pth_vee : ∀ (s : Nat) {k x : Nat} (y : Nat), k ≤ s + x + 1 → Emb (pth k) (vee s x y)
  | 0, 0, _, _, _ => Emb.leaf_emb _
  | 0, j + 1, x, y, h =>
    Emb.root (as := [pth j]) (bs := [pth x, pth y]) (fun _ => ⟨0, by simp⟩) (fun i j _ => by
        match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl)
      fun i => by match i with | ⟨0, _⟩ => exact emb_pth (by omega)
  | s + 1, 0, _, _, _ => Emb.leaf_emb _
  | s + 1, j + 1, x, y, h => emb_node1 (emb_pth_vee s y (by omega))

def oP6 : List Tree := [T1, T2, pth 5]

def codeP6 (s x y : Nat) : Nat := 5 + 16 * s + 4 * x + y

noncomputable def ptP6 (t : Tree) : Pt :=
  match gShape t with
  | .inl k => (0, k, 0)
  | .inr (s, x, y) => (0, codeP6 s x y, 0)

theorem shape_P6 {t : Tree} (h : Alive oP6 t) :
    (∃ k, gShape t = .inl k ∧ k ≤ 4 ∧ Equiv t (pth k)) ∨
    (∃ s x y, gShape t = .inr (s, x, y) ∧ y ≤ x ∧ s + x ≤ 3 ∧ Equiv t (vee s x y)) := by
  have h1 : ¬ Emb T1 t := h _ (by simp [oP6])
  have h2 : ¬ Emb T2 t := h _ (by simp [oP6])
  have h3 : ¬ Emb (pth 5) t := h _ (by simp [oP6])
  obtain ⟨hl, hr⟩ := gShape_spec t h1 h2
  cases e : gShape t with
  | inl k =>
    have he := hl k e
    refine Or.inl ⟨k, rfl, Classical.byContradiction fun hk => h3 (Emb.trans (emb_pth (by omega)) he.2.1), he⟩
  | inr p =>
    obtain ⟨s, x, y⟩ := p
    obtain ⟨hxy, he⟩ := hr s x y e
    refine Or.inr ⟨s, x, y, rfl, hxy, Classical.byContradiction fun hk =>
      h3 (Emb.trans (emb_pth_vee s y (by omega)) he.2.1), he⟩

def famsP6 : List FSpec := [⟨.tok 69, 0⟩]

noncomputable def modelP6 : Model oP6 where
  fams := famsP6
  pt := ptP6
  in_fam := by
    intro t ht
    rcases shape_P6 ht with ⟨k, e, hk, -⟩ | ⟨s, x, y, e, hxy, hsx, -⟩ <;> simp only [ptP6, e]
    · exact ⟨by show k < 69; omega, rfl⟩
    · exact ⟨by show codeP6 s x y < 69; unfold codeP6; omega, rfl⟩
  ord := by
    intro t t' ht ht' _ hle
    rcases shape_P6 ht with ⟨k, e, hk, he⟩ | ⟨s, x, y, e, hxy, hsx, he⟩ <;>
      rcases shape_P6 ht' with ⟨k', e', hk', he'⟩ | ⟨s', x', y', e', hxy', hsx', he'⟩ <;>
      simp only [ptP6, e, e', PtLe, famsP6, List.getD_cons_zero, codeP6] at hle
    · exact Equiv.trans3 he he' (emb_pth (by have := hle.1; omega))
    · have := hle.1; omega
    · have := hle.1; omega
    · have : s = s' ∧ x = x' ∧ y = y' :=
        codeP6_inj s x y s' x' y' (by omega) (by omega) (by omega) (by omega) (by have := hle.1; omega)
      obtain ⟨rfl, rfl, rfl⟩ := this
      exact Equiv.trans3 he he' (Emb.refl _)

theorem phiP6 : (initSt famsP6).phi 7 ≤ restBound := by native_decide

theorem bound_P6 (seq : List Tree) (h : Continues oP6 seq) : seq.length - 3 ≤ restBound :=
  Nat.le_trans (model_bound modelP6 seq h) phiP6
