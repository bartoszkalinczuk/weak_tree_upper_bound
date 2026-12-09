import TreeCert.Lemma1
import TreeCert.Bridge

/-!
# Openings with first tree ((())()): paths and brooms

Avoiding `Tb = ((())())` means that every vertex with two or more children has only leaf children,
so every tree is a path `pth k` or a broom `brm s k` (a stem of `s + 1` vertices whose last vertex
has `k ≥ 2` leaves). Each second tree leaves at most three rays of brooms plus the paths; the third
tree is not needed.
-/

open Tree

def brm : Nat → Nat → Tree
  | 0, k => node (List.replicate k leafT)
  | s + 1, k => node [brm s k]

def Tb : Tree := node [node [leafT], leafT]

theorem size_brm : ∀ s k, (brm s k).size = s + 1 + k
  | 0, k => by
    rw [brm, Tree.size_node]
    have : ((List.replicate k leafT).map Tree.size).sum = k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, List.map_cons, List.sum_cons, ih]; simp [leafT, Tree.leaf, Tree.size_node]; omega
    omega
  | s + 1, k => by rw [brm, Tree.size_node]; simp [size_brm s k]; omega

theorem emb_brm_same {k k' : Nat} (h : k ≤ k') : Emb (brm 0 k) (brm 0 k') :=
  Emb.root (as := List.replicate k leafT) (bs := List.replicate k' leafT)
    (fun i => ⟨i.val, by have := i.isLt; simp at this ⊢; omega⟩)
    (fun i j e => Fin.ext (by simpa using e)) fun i => by
      simp only [List.get_eq_getElem, List.getElem_replicate]; exact Emb.refl _

theorem emb_brm_s : ∀ (s : Nat) {k k' : Nat}, k ≤ k' → Emb (brm s k) (brm s k')
  | 0, _, _, h => emb_brm_same h
  | s + 1, _, _, h => emb_node1 (emb_brm_s s h)

theorem emb_brm {s s' k k' : Nat} (hs : s ≤ s') (hk : k ≤ k') : Emb (brm s k) (brm s' k') := by
  induction s' with
  | zero => have : s = 0 := by omega
            subst this; exact emb_brm_same hk
  | succ j ih =>
    rcases Nat.lt_or_ge s (j + 1) with h | h
    · exact Emb.child (cs := [brm j k']) (List.mem_singleton.mpr rfl) (ih (by omega))
    · have : s = j + 1 := by omega
      subst this; exact emb_brm_s (j + 1) hk

/-- A path fits along the stem and one leaf. -/
theorem emb_pth_brm : ∀ (s : Nat) {a k : Nat}, 1 ≤ k → a ≤ s + 1 → Emb (pth a) (brm s k)
  | _, 0, _, _, _ => Emb.leaf_emb _
  | 0, a + 1, k, hk, ha => by
    have : a = 0 := by omega
    subst this
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact Emb.root (as := [pth 0]) (bs := List.replicate (j + 1) leafT) (fun _ => ⟨0, by simp⟩)
      (fun i j _ => by match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl)
      fun i => by match i with | ⟨0, _⟩ => exact Emb.refl _
  | s + 1, a + 1, k, hk, ha => emb_node1 (emb_pth_brm s hk (by omega))

theorem leaf_children : ∀ (cs : List Tree), (∀ c ∈ cs, c.children = []) → cs = List.replicate cs.length leafT
  | [], _ => rfl
  | node [] :: cs, h => by
    rw [List.length_cons, List.replicate_succ, ← leaf_children cs (fun c hc => h c (by simp [hc]))]; rfl
  | node (d :: ds) :: cs, h => absurd (h (node (d :: ds)) List.mem_cons_self) (by simp [Tree.children])

theorem broom_shape : ∀ t : Tree, ¬ Emb Tb t →
    (∃ k, Equiv t (pth k)) ∨ ∃ s k, 2 ≤ k ∧ Equiv t (brm s k)
  | node [], _ => Or.inl ⟨0, Emb.refl _, Emb.refl _, rfl⟩
  | node [c], h => by
    have hc : ¬ Emb Tb c := fun e => h (Emb.child (List.mem_singleton.mpr rfl) e)
    rcases broom_shape c hc with ⟨k, e1, e2, e3⟩ | ⟨s, k, hk, e1, e2, e3⟩
    · refine Or.inl ⟨k + 1, emb_node1 e1, emb_node1 e2, ?_⟩
      rw [pth, Tree.size_node, Tree.size_node]; simp [e3]
    · refine Or.inr ⟨s + 1, k, hk, emb_node1 e1, emb_node1 e2, ?_⟩
      rw [brm, Tree.size_node, Tree.size_node]; simp [e3]
  | node (c1 :: c2 :: rest), h => by
    have hleaf : ∀ c ∈ c1 :: c2 :: rest, c.children = [] := by
      intro c hc
      match c, hc with
      | node [], _ => rfl
      | node (d :: ds), hc =>
        exfalso
        obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hc
        -- `node [leafT]` embeds into `c`; the leaf goes to another child
        have hc1 : Emb (node [leafT]) (node (d :: ds)) :=
          Emb.root (as := [leafT]) (bs := d :: ds) (fun _ => ⟨0, by simp⟩)
            (fun i j _ => by match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl)
            fun i => by match i with | ⟨0, _⟩ => exact Emb.leaf_emb _
        let o : Nat := if j = 0 then 1 else 0
        have ho : o < (c1 :: c2 :: rest).length := by simp [o]; split <;> omega
        refine h (Emb.root (as := [node [leafT], leafT]) (bs := c1 :: c2 :: rest)
          (fun i => if i.val = 0 then ⟨j, hj⟩ else ⟨o, ho⟩) ?_ ?_)
        · intro a b e
          match a, b with
          | ⟨0, _⟩, ⟨0, _⟩ => rfl
          | ⟨1, _⟩, ⟨1, _⟩ => rfl
          | ⟨0, _⟩, ⟨1, _⟩ => simp [o] at e; split at e <;> simp_all
          | ⟨1, _⟩, ⟨0, _⟩ => simp [o] at e; split at e <;> simp_all
        · intro a
          match a with
          | ⟨0, _⟩ => show Emb (node [leafT]) (c1 :: c2 :: rest)[j]; rw [hjc]; exact hc1
          | ⟨1, _⟩ => exact Emb.leaf_emb _
    have e := leaf_children _ hleaf
    have h2 : 2 ≤ (c1 :: c2 :: rest).length := by simp
    generalize (c1 :: c2 :: rest).length = n at e h2
    refine Or.inr ⟨0, n, h2, ?_⟩
    have : node (c1 :: c2 :: rest) = brm 0 n := by rw [brm, ← e]
    rw [this]
    exact ⟨Emb.refl _, Emb.refl _, rfl⟩

open Classical

noncomputable def bShape (t : Tree) : Sum Nat (Nat × Nat) :=
  if h : ∃ k, Equiv t (pth k) then Sum.inl (Classical.choose h)
  else if h2 : ∃ p : Nat × Nat, 2 ≤ p.2 ∧ Equiv t (brm p.1 p.2) then Sum.inr (Classical.choose h2)
  else Sum.inl 0

theorem bShape_spec (t : Tree) (h : ¬ Emb Tb t) :
    (∀ k, bShape t = Sum.inl k → Equiv t (pth k)) ∧
    (∀ s k, bShape t = Sum.inr (s, k) → 2 ≤ k ∧ Equiv t (brm s k)) := by
  unfold bShape
  by_cases hp : ∃ k, Equiv t (pth k)
  · rw [dite_eq_left_of_eq_true (eq_true hp)]
    refine ⟨fun k e => ?_, fun _ _ e => absurd e (by simp)⟩
    have hc := Classical.choose_spec hp
    rw [Sum.inl.inj e] at hc
    exact hc
  · rw [dite_eq_right_of_eq_false (eq_false hp)]
    have hv : ∃ p : Nat × Nat, 2 ≤ p.2 ∧ Equiv t (brm p.1 p.2) := by
      rcases broom_shape t h with hk | ⟨s, k, hk, he⟩
      · exact absurd hk hp
      · exact ⟨(s, k), hk, he⟩
    rw [dite_eq_left_of_eq_true (eq_true hv)]
    refine ⟨fun _ e => absurd e (by simp), fun s k e => ?_⟩
    have hc := Classical.choose_spec hv
    rw [Sum.inr.inj e] at hc
    exact hc

/-- A model for an opening containing `Tb`: paths are family 0 (a ray with offset 0); a broom
`brm s k` allowed by `okB` goes to the point `bpt s k` of a ray. -/
noncomputable def broomModel (o : List Tree) (hTb : Tb ∈ o) (fams : List FSpec)
    (okB : Nat → Nat → Prop) (bpt : Nat → Nat → Pt)
    (hok : ∀ t s k, Alive o t → 2 ≤ k → Equiv t (brm s k) → okB s k)
    (h0 : fams.getD 0 dfltFam = ⟨.ray, 0⟩)
    (hin : ∀ s k, 2 ≤ k → okB s k → (bpt s k).1 ≠ 0 ∧
      ∃ off, fams.getD (bpt s k).1 dfltFam = ⟨.ray, off⟩ ∧ 1 ≤ (bpt s k).2.1 ∧ (bpt s k).2.2 = 0 ∧
        s + 1 + k = off + (bpt s k).2.1)
    (hord : ∀ s k s' k', 2 ≤ k → okB s k → 2 ≤ k' → okB s' k' → (bpt s k).1 = (bpt s' k').1 →
      (bpt s k).2.1 ≤ (bpt s' k').2.1 → s ≤ s' ∧ k ≤ k') : Model o where
  fams := fams
  pt t := match bShape t with
    | .inl k => (0, k + 1, 0)
    | .inr (s, k) => bpt s k
  in_fam := by
    intro t ht
    obtain ⟨hl, hr⟩ := bShape_spec t (ht _ hTb)
    cases e : bShape t with
    | inl k =>
      simp only
      rw [h0]
      refine ⟨Nat.succ_pos k, rfl, ?_⟩
      show t.size = 0 + (k + 1)
      rw [(hl k e).2.2, size_pth]; omega
    | inr p =>
      obtain ⟨s, k⟩ := p
      obtain ⟨hk, he⟩ := hr s k e
      obtain ⟨-, off, hf, h1, h2, h3⟩ := hin s k hk (hok t s k ht hk he)
      simp only
      rw [hf]
      refine ⟨h1, h2, ?_⟩
      show t.size = off + (bpt s k).2.1
      rw [he.2.2, size_brm]; omega
  ord := by
    intro t t' ht ht' hi hle
    obtain ⟨hl, hr⟩ := bShape_spec t (ht _ hTb)
    obtain ⟨hl', hr'⟩ := bShape_spec t' (ht' _ hTb)
    cases e : bShape t with
    | inl k =>
      cases e' : bShape t' with
      | inl k' =>
        simp only [e, e'] at hle
        rw [h0] at hle
        simp only [PtLe] at hle
        exact Equiv.trans3 (hl k e) (hl' k' e') (emb_pth (by omega))
      | inr p' =>
        obtain ⟨s', k'⟩ := p'
        obtain ⟨hk', he'⟩ := hr' s' k' e'
        simp only [e, e'] at hi
        exact absurd hi.symm (hin s' k' hk' (hok t' s' k' ht' hk' he')).1
    | inr p =>
      obtain ⟨s, k⟩ := p
      obtain ⟨hk, he⟩ := hr s k e
      have hokt := hok t s k ht hk he
      cases e' : bShape t' with
      | inl k' =>
        simp only [e, e'] at hi
        exact absurd hi (hin s k hk hokt).1
      | inr p' =>
        obtain ⟨s', k'⟩ := p'
        obtain ⟨hk', he'⟩ := hr' s' k' e'
        simp only [e, e'] at hi hle
        obtain ⟨-, off, hf, -⟩ := hin s k hk hokt
        rw [hf] at hle
        simp only [PtLe] at hle
        obtain ⟨h1, h2⟩ := hord s k s' k' hk hokt hk' (hok t' s' k' ht' hk' he') hi hle.1
        exact Equiv.trans3 he he' (emb_brm h1 h2)

/-! ## The four second trees -/

/-- Second tree `(()()()())`: at most three leaves, so `k ∈ {2, 3}`. -/
noncomputable def modelB1 (o : List Tree) (h1 : Tb ∈ o) (h2 : brm 0 4 ∈ o) : Model o :=
  broomModel o h1 [⟨.ray, 0⟩, ⟨.ray, 2⟩, ⟨.ray, 3⟩] (fun _ k => k ≤ 3) (fun s k => (k - 1, s + 1, 0))
    (fun t s k ht hk he => Classical.byContradiction fun hc =>
      ht _ h2 (Emb.trans (emb_brm (Nat.zero_le s) (by omega)) he.2.1))
    rfl
    (fun s k hk hok => by
      refine ⟨by omega, ?_⟩
      rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
      · exact ⟨2, rfl, by simp, rfl, by simp <;> omega⟩
      · exact ⟨3, rfl, by simp, rfl, by simp <;> omega⟩)
    (fun s k s' k' hk _ hk' _ hi hle => by simp at hi hle; omega)

/-- Second tree `((()()()))`: the stem has one vertex, or there are two leaves. -/
noncomputable def modelB2 (o : List Tree) (h1 : Tb ∈ o) (h2 : brm 1 3 ∈ o) : Model o :=
  broomModel o h1 [⟨.ray, 0⟩, ⟨.ray, 2⟩, ⟨.ray, 3⟩] (fun s k => s = 0 ∨ k = 2)
    (fun s k => if s = 0 then (1, k - 1, 0) else (2, s, 0))
    (fun t s k ht hk he => Classical.byContradiction fun hc =>
      ht _ h2 (Emb.trans (emb_brm (by omega) (by omega)) he.2.1))
    rfl
    (fun s k hk hok => by
      by_cases hs : s = 0
      · subst hs
        exact ⟨by simp, 2, by simp, by simp <;> omega, by simp, by simp <;> omega⟩
      · have hk2 : k = 2 := by omega
        subst hk2
        exact ⟨by simp [hs], 3, by simp [hs], by simp [hs] <;> omega, by simp [hs], by simp [hs] <;> omega⟩)
    (fun s k s' k' hk hok hk' hok' hi hle => by
      by_cases hs : s = 0 <;> by_cases hs' : s' = 0 <;> simp [hs, hs'] at hi hle <;> omega)

/-- Second tree `(((()())))`: the stem has at most two vertices. -/
noncomputable def modelB3 (o : List Tree) (h1 : Tb ∈ o) (h2 : brm 2 2 ∈ o) : Model o :=
  broomModel o h1 [⟨.ray, 0⟩, ⟨.ray, 2⟩, ⟨.ray, 3⟩] (fun s _ => s ≤ 1) (fun s k => (s + 1, k - 1, 0))
    (fun t s k ht hk he => Classical.byContradiction fun hc =>
      ht _ h2 (Emb.trans (emb_brm (by omega) hk) he.2.1))
    rfl
    (fun s k hk hok => by
      refine ⟨by omega, ?_⟩
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · exact ⟨2, rfl, by simp <;> omega, rfl, by simp <;> omega⟩
      · exact ⟨3, rfl, by simp <;> omega, rfl, by simp <;> omega⟩)
    (fun s k s' k' hk _ hk' _ hi hle => by simp at hi hle; omega)

/-- Second tree `((((()))))`: the stem has at most three vertices. -/
noncomputable def modelB4 (o : List Tree) (h1 : Tb ∈ o) (h2 : pth 4 ∈ o) : Model o :=
  broomModel o h1 [⟨.ray, 0⟩, ⟨.ray, 2⟩, ⟨.ray, 3⟩, ⟨.ray, 4⟩] (fun s _ => s ≤ 2)
    (fun s k => (s + 1, k - 1, 0))
    (fun t s k ht hk he => Classical.byContradiction fun hc =>
      ht _ h2 (Emb.trans (emb_pth_brm s (by omega) (by omega)) he.2.1))
    rfl
    (fun s k hk hok => by
      refine ⟨by omega, ?_⟩
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
      · exact ⟨2, rfl, by simp <;> omega, rfl, by simp <;> omega⟩
      · exact ⟨3, rfl, by simp <;> omega, rfl, by simp <;> omega⟩
      · exact ⟨4, rfl, by simp <;> omega, rfl, by simp <;> omega⟩)
    (fun s k s' k' hk _ hk' _ hi hle => by simp at hi hle; omega)

theorem phiB123 : (initSt [⟨.ray, 0⟩, ⟨.ray, 2⟩, ⟨.ray, 3⟩]).phi 7 ≤ restBound := by native_decide
theorem phiB4 : (initSt [⟨.ray, 0⟩, ⟨.ray, 2⟩, ⟨.ray, 3⟩, ⟨.ray, 4⟩]).phi 7 ≤ restBound := by native_decide

theorem bound_B1 (o : List Tree) (h1 : Tb ∈ o) (h2 : brm 0 4 ∈ o) (seq : List Tree) (h : Continues o seq) :
    seq.length - 3 ≤ restBound := Nat.le_trans (model_bound (modelB1 o h1 h2) seq h) phiB123
theorem bound_B2 (o : List Tree) (h1 : Tb ∈ o) (h2 : brm 1 3 ∈ o) (seq : List Tree) (h : Continues o seq) :
    seq.length - 3 ≤ restBound := Nat.le_trans (model_bound (modelB2 o h1 h2) seq h) phiB123
theorem bound_B3 (o : List Tree) (h1 : Tb ∈ o) (h2 : brm 2 2 ∈ o) (seq : List Tree) (h : Continues o seq) :
    seq.length - 3 ≤ restBound := Nat.le_trans (model_bound (modelB3 o h1 h2) seq h) phiB123
theorem bound_B4 (o : List Tree) (h1 : Tb ∈ o) (h2 : pth 4 ∈ o) (seq : List Tree) (h : Continues o seq) :
    seq.length - 3 ≤ restBound := Nat.le_trans (model_bound (modelB4 o h1 h2) seq h) phiB4
