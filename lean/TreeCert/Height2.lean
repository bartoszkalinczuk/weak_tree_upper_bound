import TreeCert.Perm
import TreeCert.Brooms

/-!
# Trees of height at most 2 (first tree `(((())))`)

`h2 ds` is the root with children carrying `ds[i]` leaves. Avoiding `pth 3` means `t = h2 (hDegs t)`.
Sorting the degrees decreasingly (`sortD`) gives an equivalent tree, and prefix dominance of sorted
degree lists gives embeddings.
-/

open Tree

def h2 (ds : List Nat) : Tree := node (ds.map (brm 0))

def hDegs (t : Tree) : List Nat := t.children.map fun c => c.children.length

def sortD (ds : List Nat) : List Nat := (Phase.sort ds).reverse

theorem sortD_perm (ds : List Nat) : (sortD ds).Perm ds :=
  (List.reverse_perm _).trans (Phase.perm_sort ds)

theorem sortD_sorted (ds : List Nat) : (sortD ds).Pairwise (· ≥ ·) := by
  unfold sortD
  rw [List.pairwise_reverse]
  exact Phase.sorted_sort ds

theorem sorted_le {l : List Nat} (h : l.Pairwise (· ≥ ·)) {i j : Nat} (hij : i ≤ j) (hj : j < l.length) :
    l[j] ≤ l[i]'(by omega) := by
  rcases Nat.lt_or_eq_of_le hij with h' | rfl
  · exact List.pairwise_iff_getElem.mp h i j (by omega) hj h'
  · exact Nat.le_refl _

theorem size_h2 (ds : List Nat) : (h2 ds).size = 1 + ds.length + ds.sum := by
  unfold h2
  rw [Tree.size_node]
  induction ds with
  | nil => simp
  | cons d ds ih => simp only [List.map_cons, List.sum_cons, size_brm, List.length_cons] at ih ⊢; omega

theorem equiv_h2_sort (ds : List Nat) : Equiv (h2 ds) (h2 (sortD ds)) :=
  equiv_of_perm ((sortD_perm ds).symm.map (brm 0))

/-- Prefix dominance gives an embedding. -/
theorem emb_h2_prefix {ds ds' : List Nat} (hl : ds.length ≤ ds'.length)
    (h : ∀ i (hi : i < ds.length), ds[i] ≤ ds'[i]'(by omega)) : Emb (h2 ds) (h2 ds') :=
  Emb.root (as := ds.map (brm 0)) (bs := ds'.map (brm 0))
    (fun i => ⟨i.val, by have := i.isLt; simp at this ⊢; omega⟩)
    (fun i j e => Fin.ext (by simpa using e))
    fun i => by
      have := i.isLt
      simp only [List.length_map] at this
      simp only [List.get_eq_getElem, List.getElem_map]
      exact emb_brm_same (h i this)

theorem emb_into_child {a c : Tree} {cs : List Tree} (hc : c ∈ cs) (h : Emb a c) : Emb (node [a]) (node cs) :=
  Emb.root (as := [a]) (bs := cs) (fun _ => ⟨cs.idxOf c, List.idxOf_lt_length_of_mem hc⟩)
    (fun i j _ => by match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl)
    fun i => by
      match i with
      | ⟨0, _⟩ =>
        show Emb a (cs[cs.idxOf c]'(List.idxOf_lt_length_of_mem hc))
        rw [List.getElem_idxOf]; exact h

/-- A tree avoiding the 4-vertex path has height at most 2. -/
theorem h2_shape (t : Tree) (h : ¬ Emb (pth 3) t) : t = h2 (hDegs t) := by
  obtain ⟨cs⟩ := t
  have key : ∀ c ∈ cs, c = brm 0 c.children.length := by
    intro c hc
    obtain ⟨gs⟩ := c
    have hg : ∀ g ∈ gs, g.children = [] := by
      intro g hg
      obtain ⟨xs⟩ := g
      cases xs with
      | nil => rfl
      | cons x xs =>
        exfalso
        exact h (emb_into_child hc (emb_into_child hg (emb_into_child (List.mem_cons_self) (Emb.leaf_emb x))))
    show node gs = brm 0 gs.length
    rw [brm, ← leaf_children gs hg]
  have e1 : cs = cs.map fun c => brm 0 c.children.length := by
    conv => lhs; rw [← List.map_id cs]
    exact List.map_congr_left key
  unfold h2 hDegs
  show node cs = node ((cs.map fun c => c.children.length).map (brm 0))
  rw [List.map_map]
  exact congrArg node e1

/-- Sorted degree list of a tree. -/
def sdeg (t : Tree) : List Nat := sortD (hDegs t)

theorem equiv_sdeg {t : Tree} (h : ¬ Emb (pth 3) t) : Equiv t (h2 (sdeg t)) := by
  have e := h2_shape t h
  have := equiv_h2_sort (hDegs t)
  rw [← e] at this
  exact this

theorem size_sdeg {t : Tree} (h : ¬ Emb (pth 3) t) : t.size = 1 + (sdeg t).length + (sdeg t).sum := by
  rw [(equiv_sdeg h).2.2, size_h2]

/-- A model for an opening containing `pth 3`, with points computed from the sorted degree list. -/
noncomputable def h2Model (o : List Tree) (hT : pth 3 ∈ o) (fams : List FSpec) (P : List Nat → Prop)
    (hpt : List Nat → Pt) (hok : ∀ t, Alive o t → P (sdeg t))
    (hin : ∀ sd, sd.Pairwise (· ≥ ·) → P sd →
      InFam (fams.getD (hpt sd).1 dfltFam) (hpt sd) (1 + sd.length + sd.sum))
    (hord : ∀ sd sd', sd.Pairwise (· ≥ ·) → sd'.Pairwise (· ≥ ·) → P sd → P sd' →
      (hpt sd).1 = (hpt sd').1 → PtLe (fams.getD (hpt sd).1 dfltFam) (hpt sd) (hpt sd') →
      Emb (h2 sd) (h2 sd')) : Model o where
  fams := fams
  pt t := hpt (sdeg t)
  in_fam t ht := by
    rw [size_sdeg (ht _ hT)]
    exact hin _ (sortD_sorted _) (hok t ht)
  ord t t' ht ht' hi hle :=
    Equiv.trans3 (equiv_sdeg (ht _ hT)) (equiv_sdeg (ht' _ hT))
      (hord _ _ (sortD_sorted _) (sortD_sorted _) (hok t ht) (hok t' ht') hi hle)

theorem sum_eq_zero_of {l : List Nat} (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.sum_cons]; rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sorted_head_zero {l : List Nat} (hs : l.Pairwise (· ≥ ·)) {h0 : 0 < l.length}
    (hz : l[0] = 0) : ∀ x ∈ l, x = 0 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := sorted_le hs (Nat.zero_le i) hi
  omega

/-- Avoiding `h2 ds0` (sorted) forces some entry below. -/
theorem not_dom {o : List Tree} {t : Tree} (hT : pth 3 ∈ o) (ht : Alive o t) {ds0 : List Nat}
    (h0 : h2 ds0 ∈ o) (hl : ds0.length ≤ (sdeg t).length) :
    ∃ i, ∃ hi : i < ds0.length, (sdeg t)[i]'(by omega) < ds0[i] := by
  refine Classical.byContradiction fun hn => ht _ h0 (Emb.trans (emb_h2_prefix hl fun i hi => ?_)
    (equiv_sdeg (ht _ hT)).2.1)
  exact Classical.byContradiction fun hc => hn ⟨i, hi, by omega⟩

/-! ## Second tree `((())(()))`: at most one child carries leaves -/

def hptH1 : List Nat → Pt
  | [] => (2, 0, 0)
  | m :: rest => if m = 0 then (1, rest.length + 1, 0) else (0, m, rest.length + 1)

theorem tail_zero {m : Nat} {rest : List Nat}
    (hP : ∀ i (hi : i < (m :: rest).length), 1 ≤ i → (m :: rest)[i] = 0) : ∀ x ∈ rest, x = 0 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := hP (i + 1) (by simp; omega) (by omega)
  simpa using this

noncomputable def modelH1 (o : List Tree) (hT : pth 3 ∈ o) (h2o : h2 [1, 1] ∈ o) : Model o :=
  h2Model o hT [⟨.quad, 1⟩, ⟨.ray, 1⟩, ⟨.tok 1, 0⟩]
    (fun sd => ∀ i (hi : i < sd.length), 1 ≤ i → sd[i] = 0) hptH1
    (fun t ht i hi h1 => by
      have hs : (sdeg t).Pairwise (· ≥ ·) := sortD_sorted _
      obtain ⟨j, hj, hlt⟩ := not_dom hT ht h2o (by simp; omega)
      simp only [List.length_cons, List.length_nil] at hj
      have hj' : (sdeg t)[j]'(by omega) = 0 := by
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp at hlt <;> omega
      have := sorted_le hs (show j ≤ i by omega) hi
      omega)
    (fun sd hs hP => by
      match sd, hs, hP with
      | [], _, _ => exact ⟨by decide, rfl⟩
      | m :: rest, hs, hP =>
        have hz := tail_zero hP
        have hsum : (m :: rest).sum = m := by rw [List.sum_cons, sum_eq_zero_of hz]; omega
        rw [hsum]
        by_cases hm : m = 0
        · subst hm
          show 1 ≤ rest.length + 1 ∧ 0 = 0 ∧ 1 + (rest.length + 1) + 0 = 1 + (rest.length + 1)
          omega
        · simp only [hptH1, hm, ite_false]
          show 1 ≤ m ∧ 1 ≤ rest.length + 1 ∧ 1 + (rest.length + 1) + m = 1 + m + (rest.length + 1)
          omega)
    (fun sd sd' hs hs' hP hP' hi hle => by
      match sd, sd', hs, hs', hP, hP' with
      | [], [], _, _, _, _ => exact Emb.refl _
      | [], m :: rest, _, _, _, _ => simp [hptH1] at hi; split at hi <;> simp at hi
      | m :: rest, [], _, _, _, _ => simp [hptH1] at hi; split at hi <;> simp at hi
      | m :: rest, m' :: rest', hs, hs', hP, hP' =>
        have hz := tail_zero hP
        by_cases hm : m = 0 <;> by_cases hm' : m' = 0 <;>
          simp only [hptH1, hm, hm', ite_true, ite_false] at hi hle
        · simp only [PtLe, List.getD_cons_succ, List.getD_cons_zero] at hle
          refine emb_h2_prefix (by simp; omega) fun i hi' => ?_
          have : ∀ x ∈ m :: rest, x = 0 := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hm
            · exact hz x hx
          rw [this _ (List.getElem_mem hi')]; exact Nat.zero_le _
        · simp at hi
        · simp at hi
        · simp only [PtLe, List.getD_cons_zero] at hle
          obtain ⟨hl1, hl2⟩ := hle
          refine emb_h2_prefix (by simp at hl2 ⊢; omega) fun i hi' => ?_
          cases i with
          | zero => simpa using hl1
          | succ j =>
            have := hz _ (List.getElem_mem (by simpa using hi'))
            simp only [List.getElem_cons_succ]; rw [this]; exact Nat.zero_le _)

/-! ## Second tree `((())()())`: at most two children, or only leaves -/

def hptH3 : List Nat → Pt
  | [] => (3, 0, 0)
  | [m] => (1, m + 1, 0)
  | [m1, m2] => (0, m1 + 1, m2 + 1)
  | _ :: _ :: _ :: rest => (2, rest.length + 3, 0)

theorem all_zero_emb {sd sd' : List Nat} (hz : ∀ x ∈ sd, x = 0) (hl : sd.length ≤ sd'.length) :
    Emb (h2 sd) (h2 sd') :=
  emb_h2_prefix hl fun i hi => by rw [hz _ (List.getElem_mem hi)]; exact Nat.zero_le _

noncomputable def modelH3 (o : List Tree) (hT : pth 3 ∈ o) (h2o : h2 [1, 0, 0] ∈ o) : Model o :=
  h2Model o hT [⟨.tri, 1⟩, ⟨.ray, 1⟩, ⟨.ray, 1⟩, ⟨.tok 1, 0⟩]
    (fun sd => sd.length ≤ 2 ∨ ∀ x ∈ sd, x = 0) hptH3
    (fun t ht => by
      by_cases hl : (sdeg t).length ≤ 2
      · exact Or.inl hl
      right
      obtain ⟨j, hj, hlt⟩ := not_dom hT ht h2o (by simp; omega)
      simp only [List.length_cons, List.length_nil] at hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp at hlt
      exact sorted_head_zero (h0 := by omega) (sortD_sorted _) (by simpa using hlt))
    (fun sd hs hP => by
      match sd, hs, hP with
      | [], _, _ => exact ⟨by decide, rfl⟩
      | [m], _, _ => show 1 ≤ m + 1 ∧ 0 = 0 ∧ 1 + 1 + (m + 0) = 1 + (m + 1); omega
      | [m1, m2], hs, _ =>
        have := List.rel_of_pairwise_cons hs (List.mem_singleton.mpr rfl)
        show 1 ≤ m2 + 1 ∧ m2 + 1 ≤ m1 + 1 ∧ 1 + 2 + (m1 + (m2 + 0)) = 1 + (m1 + 1) + (m2 + 1)
        omega
      | a :: b :: c :: rest, _, hP =>
        rcases hP with hP | hP
        · simp at hP
        · rw [sum_eq_zero_of hP]
          show 1 ≤ rest.length + 3 ∧ 0 = 0 ∧ 1 + (rest.length + 3) + 0 = 1 + (rest.length + 3)
          omega)
    (fun sd sd' hs hs' hP hP' hi hle => by
      match sd, sd', hP with
      | [], [], _ => exact Emb.refl _
      | [m], [m'], _ =>
        simp only [hptH3, PtLe, List.getD_cons_succ, List.getD_cons_zero] at hle
        exact emb_h2_prefix (by simp) fun i hi => by
          match i, hi with | 0, _ => simp; omega
      | [m1, m2], [m1', m2'], _ =>
        simp only [hptH3, PtLe, List.getD_cons_zero] at hle
        exact emb_h2_prefix (by simp) fun i hi => by
          match i, hi with
          | 0, _ => simp; omega
          | 1, _ => simp; omega
      | a :: b :: c :: rest, a' :: b' :: c' :: rest', hP =>
        simp only [hptH3, PtLe, List.getD_cons_succ, List.getD_cons_zero] at hle
        rcases hP with hP | hP
        · simp at hP
        · exact all_zero_emb hP (by simp; omega)
      | [], [_], _ => simp [hptH3] at hi
      | [], [_, _], _ => simp [hptH3] at hi
      | [], _ :: _ :: _ :: _, _ => simp [hptH3] at hi
      | [_], [], _ => simp [hptH3] at hi
      | [_, _], [], _ => simp [hptH3] at hi
      | _ :: _ :: _ :: _, [], _ => simp [hptH3] at hi
      | [_], [_, _], _ => simp [hptH3] at hi
      | [_], _ :: _ :: _ :: _, _ => simp [hptH3] at hi
      | [_, _], [_], _ => simp [hptH3] at hi
      | [_, _], _ :: _ :: _ :: _, _ => simp [hptH3] at hi
      | _ :: _ :: _ :: _, [_], _ => simp [hptH3] at hi
      | _ :: _ :: _ :: _, [_, _], _ => simp [hptH3] at hi)

/-! ## Second tree `((()())())`: one child, or every child has at most one leaf -/

theorem sum_le_length_of_le1 : ∀ {l : List Nat}, (∀ x ∈ l, x ≤ 1) → l.sum ≤ l.length
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have := h x (by simp)
    have := sum_le_length_of_le1 (l := l) (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons]; omega

/-- In a decreasing 0/1 list, the ones come first: `l[i] = 1 ↔ i < l.sum`. -/
theorem ones_iff : ∀ {l : List Nat}, l.Pairwise (· ≥ ·) → (∀ x ∈ l, x ≤ 1) →
    ∀ i (hi : i < l.length), (l[i] = 1 ↔ i < l.sum)
  | [], _, _, i, hi => absurd hi (by simp)
  | x :: r, hs, h1, i, hi => by
    have hx := h1 x (by simp)
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
    · have hz : ∀ y ∈ (0 :: r), y = 0 := sorted_head_zero (h0 := by simp) hs (by simp)
      rw [sum_eq_zero_of hz, hz _ (List.getElem_mem hi)]; omega
    · have ih := ones_iff (List.Pairwise.of_cons hs) (fun y hy => h1 y (by simp [hy]))
      cases i with
      | zero => simp; omega
      | succ j =>
        simp only [List.getElem_cons_succ, List.sum_cons]
        have := ih j (by simpa using hi)
        omega

theorem eq_zero_of_sum_zero : ∀ {l : List Nat}, l.sum = 0 → ∀ x ∈ l, x = 0
  | [], _, x, hx => absurd hx (by simp)
  | y :: l, h, x, hx => by
    simp only [List.sum_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact eq_zero_of_sum_zero (by omega) x hx

def hptH4 : List Nat → Pt
  | [] => (3, 0, 0)
  | [m] => (1, m + 1, 0)
  | a :: b :: rest => if (a :: b :: rest).sum = 0 then (2, rest.length + 2, 0)
      else (0, rest.length + 2, (a :: b :: rest).sum)

noncomputable def modelH4 (o : List Tree) (hT : pth 3 ∈ o) (h2o : h2 [2, 0] ∈ o) : Model o :=
  h2Model o hT [⟨.tri, 1⟩, ⟨.ray, 1⟩, ⟨.ray, 1⟩, ⟨.tok 1, 0⟩]
    (fun sd => sd.length ≤ 1 ∨ ∀ x ∈ sd, x ≤ 1) hptH4
    (fun t ht => by
      by_cases hl : (sdeg t).length ≤ 1
      · exact Or.inl hl
      right
      obtain ⟨j, hj, hlt⟩ := not_dom hT ht h2o (by simp; omega)
      simp only [List.length_cons, List.length_nil] at hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp at hlt
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hs : (sdeg t).Pairwise (· ≥ ·) := sortD_sorted _
      have := sorted_le hs (Nat.zero_le i) hi
      omega)
    (fun sd hs hP => by
      match sd, hs, hP with
      | [], _, _ => exact ⟨by decide, rfl⟩
      | [m], _, _ => show 1 ≤ m + 1 ∧ 0 = 0 ∧ 1 + 1 + (m + 0) = 1 + (m + 1); omega
      | a :: b :: rest, _, hP =>
        rcases hP with hP | hP
        · simp at hP
        · have hsl := sum_le_length_of_le1 hP
          simp only [List.length_cons] at hsl
          by_cases h0 : (a :: b :: rest).sum = 0
          · rw [show hptH4 (a :: b :: rest) = (2, rest.length + 2, 0) by rw [hptH4, ite_eq_left h0]]
            show InFam ⟨.ray, 1⟩ (2, rest.length + 2, 0) (1 + (a :: b :: rest).length + (a :: b :: rest).sum)
            refine ⟨by simp, rfl, ?_⟩
            simp only [List.length_cons, h0]; omega
          · rw [show hptH4 (a :: b :: rest) = (0, rest.length + 2, (a :: b :: rest).sum) by
              rw [hptH4, ite_eq_right h0]]
            show 1 ≤ (a :: b :: rest).sum ∧ (a :: b :: rest).sum ≤ rest.length + 2 ∧
              1 + (a :: b :: rest).length + (a :: b :: rest).sum = 1 + (rest.length + 2) + (a :: b :: rest).sum
            simp only [List.length_cons]
            refine ⟨?_, ?_, ?_⟩ <;> first | omega | trivial)
    (fun sd sd' hs hs' hP hP' hi hle => by
      match sd, sd', hP, hP' with
      | [], [], _, _ => exact Emb.refl _
      | [m], [m'], _, _ =>
        simp only [hptH4, PtLe, List.getD_cons_succ, List.getD_cons_zero] at hle
        exact emb_h2_prefix (by simp) fun i hi => by
          match i, hi with | 0, _ => simp; omega
      | a :: b :: rest, a' :: b' :: rest', hP, hP' =>
        rcases hP with hP | hP
        · simp at hP
        rcases hP' with hP' | hP'
        · simp at hP'
        by_cases h0 : (a :: b :: rest).sum = 0 <;> by_cases h0' : (a' :: b' :: rest').sum = 0 <;>
          simp only [hptH4, h0, h0', ite_true, ite_false] at hi hle
        · simp only [PtLe, List.getD_cons_succ, List.getD_cons_zero] at hle
          exact all_zero_emb (eq_zero_of_sum_zero h0) (by simp; omega)
        · simp at hi
        · simp at hi
        · simp only [PtLe, List.getD_cons_zero] at hle
          obtain ⟨hl1, hl2⟩ := hle
          refine emb_h2_prefix (by simp at hl1 ⊢; omega) fun i hi' => ?_
          have h1 := hP _ (List.getElem_mem hi')
          by_cases hz : (a :: b :: rest)[i] = 0
          · rw [hz]; exact Nat.zero_le _
          · have hone : (a :: b :: rest)[i] = 1 := by omega
            have hlt := (ones_iff hs hP i hi').mp hone
            have hsl' := sum_le_length_of_le1 hP'
            have hi'' : i < (a' :: b' :: rest').length := by
              simp only [List.length_cons] at hsl' ⊢; omega
            have h1' := (ones_iff hs' hP' i hi'').mpr (by omega)
            omega
      | [], [_], _, _ => simp [hptH4] at hi
      | [], _ :: _ :: _, _, _ => simp only [hptH4] at hi; split at hi <;> simp at hi
      | [_], [], _, _ => simp [hptH4] at hi
      | _ :: _ :: _, [], _, _ => simp only [hptH4] at hi; split at hi <;> simp at hi
      | [_], _ :: _ :: _, _, _ => simp only [hptH4] at hi; split at hi <;> simp at hi
      | _ :: _ :: _, [_], _, _ => simp only [hptH4] at hi; split at hi <;> simp at hi)

/-! ## Second tree `(()()()())`: at most three children with at most three leaves each -/

theorem code4_inj (l a b c l' a' b' c' : Nat) (_hl : l < 4) (ha : a < 4) (hb : b < 4) (hc : c < 4)
    (_hl' : l' < 4) (ha' : a' < 4) (hb' : b' < 4) (hc' : c' < 4)
    (e : l * 64 + a * 16 + b * 4 + c = l' * 64 + a' * 16 + b' * 4 + c') :
    l = l' ∧ a = a' ∧ b = b' ∧ c = c' := by
  have m4 := congrArg (· % 4) e
  have m16 := congrArg (· % 16) e
  have m64 := congrArg (· % 64) e
  omega

def codeH2 (sd : List Nat) : Nat := sd.length * 64 + sd.getD 0 0 * 16 + sd.getD 1 0 * 4 + sd.getD 2 0

theorem getD_le3 {sd : List Nat} (h : ∀ x ∈ sd, x ≤ 3) (i : Nat) : sd.getD i 0 ≤ 3 := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : sd[i]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? hx)

theorem h2_zero4 : h2 [0, 0, 0, 0] = brm 0 4 := by decide

noncomputable def modelH2 (o : List Tree) (hT : pth 3 ∈ o) (h2o : h2 [0, 0, 0, 0] ∈ o) : Model o :=
  h2Model o hT [⟨.tok 256, 0⟩] (fun sd => sd.length ≤ 3 ∧ ∀ x ∈ sd, x ≤ 3) (fun sd => (0, codeH2 sd, 0))
    (fun t ht => by
      refine ⟨Classical.byContradiction fun hl => ?_, fun x hx => Classical.byContradiction fun hx4 => ?_⟩
      · obtain ⟨j, hj, hlt⟩ := not_dom hT ht h2o (by simp; omega)
        simp only [List.length_cons, List.length_nil] at hj
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp at hlt
      · have hT2 : Emb (h2 [0, 0, 0, 0]) (h2 (sdeg t)) := by
          rw [h2_zero4]
          exact Emb.child (List.mem_map.mpr ⟨x, hx, rfl⟩) (emb_brm_same (by omega))
        exact ht _ h2o (Emb.trans hT2 (equiv_sdeg (ht _ hT)).2.1))
    (fun sd _ hP => by
      have := getD_le3 hP.2 0
      have := getD_le3 hP.2 1
      have := getD_le3 hP.2 2
      show codeH2 sd < 256 ∧ 0 = 0
      unfold codeH2
      omega)
    (fun sd sd' _ _ hP hP' _ hle => by
      simp only [PtLe, List.getD_cons_zero] at hle
      have e := code4_inj _ _ _ _ _ _ _ _ (by omega) (by have := getD_le3 hP.2 0; omega)
        (by have := getD_le3 hP.2 1; omega) (by have := getD_le3 hP.2 2; omega) (by omega)
        (by have := getD_le3 hP'.2 0; omega) (by have := getD_le3 hP'.2 1; omega)
        (by have := getD_le3 hP'.2 2; omega) hle.1
      have hsd : sd = sd' := by
        apply List.ext_getElem e.1
        intro i h1 h2
        have g := fun (l : List Nat) (hi : i < l.length) => (List.getD_of_lt' (l := l) 0 hi).symm
        rw [g sd h1, g sd' h2]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact e.2.1
        · exact e.2.2.1
        · exact e.2.2.2
      rw [hsd]; exact Emb.refl _)

theorem phiH1 : (initSt [⟨.quad, 1⟩, ⟨.ray, 1⟩, ⟨.tok 1, 0⟩]).phi 7 ≤ restBound := by native_decide
theorem phiH2 : (initSt [⟨.tok 256, 0⟩]).phi 7 ≤ restBound := by native_decide
theorem phiH34 : (initSt [⟨.tri, 1⟩, ⟨.ray, 1⟩, ⟨.ray, 1⟩, ⟨.tok 1, 0⟩]).phi 7 ≤ restBound := by native_decide

theorem bound_H1 (o : List Tree) (hT : pth 3 ∈ o) (h : h2 [1, 1] ∈ o) (seq : List Tree) (hc : Continues o seq) :
    seq.length - 3 ≤ restBound := Nat.le_trans (model_bound (modelH1 o hT h) seq hc) phiH1
theorem bound_H2 (o : List Tree) (hT : pth 3 ∈ o) (h : h2 [0, 0, 0, 0] ∈ o) (seq : List Tree)
    (hc : Continues o seq) : seq.length - 3 ≤ restBound :=
  Nat.le_trans (model_bound (modelH2 o hT h) seq hc) phiH2
theorem bound_H3 (o : List Tree) (hT : pth 3 ∈ o) (h : h2 [1, 0, 0] ∈ o) (seq : List Tree)
    (hc : Continues o seq) : seq.length - 3 ≤ restBound :=
  Nat.le_trans (model_bound (modelH3 o hT h) seq hc) phiH34
theorem bound_H4 (o : List Tree) (hT : pth 3 ∈ o) (h : h2 [2, 0] ∈ o) (seq : List Tree) (hc : Continues o seq) :
    seq.length - 3 ≤ restBound := Nat.le_trans (model_bound (modelH4 o hT h) seq hc) phiH34
