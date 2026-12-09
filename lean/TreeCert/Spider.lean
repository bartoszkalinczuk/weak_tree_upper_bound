import TreeCert.Height2

/-!
# Spiders (first tree `((()()))`)

Avoiding `brm 1 2 = ((()()))` means no branch vertex below the root, so every tree is a spider
`sp ks` (the root with legs `pth k`). The arithmetic is that of the height-2 trees, with legs
`pth k` in place of `brm 0 d` (both have `k + 1` vertices); the second trees `((())(()))`,
`((())()())`, `(((()))())` give the same families as for height 2.
-/

open Tree

def sp (ks : List Nat) : Tree := node (ks.map pth)

def pathLen : Tree → Nat
  | node [] => 0
  | node (c :: _) => pathLen c + 1

def sLegs (t : Tree) : List Nat := t.children.map pathLen

theorem eq_pth_of_no_cherry : ∀ c : Tree, ¬ Emb cherry c → c = pth (pathLen c)
  | node [], _ => rfl
  | node [c], h => by
    have hc : ¬ Emb cherry c := fun e => h (Emb.child (List.mem_singleton.mpr rfl) e)
    rw [pathLen, pth, ← eq_pth_of_no_cherry c hc]
  | node (c1 :: c2 :: rest), h => absurd (cherry_le (by simp)) h

theorem brm12_eq : brm 1 2 = node [cherry] := by decide

/-- A tree avoiding `((()()))` is a spider. -/
theorem sp_shape (t : Tree) (h : ¬ Emb (brm 1 2) t) : t = sp (sLegs t) := by
  obtain ⟨cs⟩ := t
  have key : ∀ c ∈ cs, c = pth (pathLen c) := fun c hc =>
    eq_pth_of_no_cherry c fun e => h (by rw [brm12_eq]; exact emb_into_child hc e)
  have e1 : cs = cs.map fun c => pth (pathLen c) := by
    conv => lhs; rw [← List.map_id cs]
    exact List.map_congr_left key
  unfold sp sLegs
  show node cs = node ((cs.map pathLen).map pth)
  rw [List.map_map]
  exact congrArg node e1

theorem size_sp (ds : List Nat) : (sp ds).size = 1 + ds.length + ds.sum := by
  unfold sp
  rw [Tree.size_node]
  induction ds with
  | nil => simp
  | cons d ds ih => simp only [List.map_cons, List.sum_cons, size_pth, List.length_cons] at ih ⊢; omega

theorem equiv_sp_sort (ds : List Nat) : Equiv (sp ds) (sp (sortD ds)) :=
  equiv_of_perm ((sortD_perm ds).symm.map (pth))

/-- Prefix dominance gives an embedding. -/
theorem emb_sp_prefix {ds ds' : List Nat} (hl : ds.length ≤ ds'.length)
    (h : ∀ i (hi : i < ds.length), ds[i] ≤ ds'[i]'(by omega)) : Emb (sp ds) (sp ds') :=
  Emb.root (as := ds.map (pth)) (bs := ds'.map (pth))
    (fun i => ⟨i.val, by have := i.isLt; simp at this ⊢; omega⟩)
    (fun i j e => Fin.ext (by simpa using e))
    fun i => by
      have := i.isLt
      simp only [List.length_map] at this
      simp only [List.get_eq_getElem, List.getElem_map]
      exact emb_pth (h i this)

/-- Sorted degree list of a tree. -/
def sleg (t : Tree) : List Nat := sortD (sLegs t)

theorem equiv_sleg {t : Tree} (h : ¬ Emb (brm 1 2) t) : Equiv t (sp (sleg t)) := by
  have e := sp_shape t h
  have := equiv_sp_sort (sLegs t)
  rw [← e] at this
  exact this

theorem size_sleg {t : Tree} (h : ¬ Emb (brm 1 2) t) : t.size = 1 + (sleg t).length + (sleg t).sum := by
  rw [(equiv_sleg h).2.2, size_sp]

/-- A model for an opening containing `brm 1 2`, with points computed from the sorted degree list. -/
noncomputable def spModel (o : List Tree) (hT : brm 1 2 ∈ o) (fams : List FSpec) (P : List Nat → Prop)
    (hpt : List Nat → Pt) (hok : ∀ t, Alive o t → P (sleg t))
    (hin : ∀ sd, sd.Pairwise (· ≥ ·) → P sd →
      InFam (fams.getD (hpt sd).1 dfltFam) (hpt sd) (1 + sd.length + sd.sum))
    (hord : ∀ sd sd', sd.Pairwise (· ≥ ·) → sd'.Pairwise (· ≥ ·) → P sd → P sd' →
      (hpt sd).1 = (hpt sd').1 → PtLe (fams.getD (hpt sd).1 dfltFam) (hpt sd) (hpt sd') →
      Emb (sp sd) (sp sd')) : Model o where
  fams := fams
  pt t := hpt (sleg t)
  in_fam t ht := by
    rw [size_sleg (ht _ hT)]
    exact hin _ (sortD_sorted _) (hok t ht)
  ord t t' ht ht' hi hle :=
    Equiv.trans3 (equiv_sleg (ht _ hT)) (equiv_sleg (ht' _ hT))
      (hord _ _ (sortD_sorted _) (sortD_sorted _) (hok t ht) (hok t' ht') hi hle)

/-- Avoiding `sp ds0` (sorted) forces some entry below. -/
theorem not_dom_sp {o : List Tree} {t : Tree} (hT : brm 1 2 ∈ o) (ht : Alive o t) {ds0 : List Nat}
    (h0 : sp ds0 ∈ o) (hl : ds0.length ≤ (sleg t).length) :
    ∃ i, ∃ hi : i < ds0.length, (sleg t)[i]'(by omega) < ds0[i] := by
  refine Classical.byContradiction fun hn => ht _ h0 (Emb.trans (emb_sp_prefix hl fun i hi => ?_)
    (equiv_sleg (ht _ hT)).2.1)
  exact Classical.byContradiction fun hc => hn ⟨i, hi, by omega⟩

noncomputable def modelS1 (o : List Tree) (hT : brm 1 2 ∈ o) (h2o : sp [1, 1] ∈ o) : Model o :=
  spModel o hT [⟨.quad, 1⟩, ⟨.ray, 1⟩, ⟨.tok 1, 0⟩]
    (fun sd => ∀ i (hi : i < sd.length), 1 ≤ i → sd[i] = 0) hptH1
    (fun t ht i hi h1 => by
      have hs : (sleg t).Pairwise (· ≥ ·) := sortD_sorted _
      obtain ⟨j, hj, hlt⟩ := not_dom_sp hT ht h2o (by simp; omega)
      simp only [List.length_cons, List.length_nil] at hj
      have hj' : (sleg t)[j]'(by omega) = 0 := by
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
          refine emb_sp_prefix (by simp; omega) fun i hi' => ?_
          have : ∀ x ∈ m :: rest, x = 0 := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hm
            · exact hz x hx
          rw [this _ (List.getElem_mem hi')]; exact Nat.zero_le _
        · simp at hi
        · simp at hi
        · simp only [PtLe, List.getD_cons_zero] at hle
          obtain ⟨hl1, hl2⟩ := hle
          refine emb_sp_prefix (by simp at hl2 ⊢; omega) fun i hi' => ?_
          cases i with
          | zero => simpa using hl1
          | succ j =>
            have := hz _ (List.getElem_mem (by simpa using hi'))
            simp only [List.getElem_cons_succ]; rw [this]; exact Nat.zero_le _)

theorem all_zero_emb_sp {sd sd' : List Nat} (hz : ∀ x ∈ sd, x = 0) (hl : sd.length ≤ sd'.length) :
    Emb (sp sd) (sp sd') :=
  emb_sp_prefix hl fun i hi => by rw [hz _ (List.getElem_mem hi)]; exact Nat.zero_le _

noncomputable def modelS2 (o : List Tree) (hT : brm 1 2 ∈ o) (h2o : sp [1, 0, 0] ∈ o) : Model o :=
  spModel o hT [⟨.tri, 1⟩, ⟨.ray, 1⟩, ⟨.ray, 1⟩, ⟨.tok 1, 0⟩]
    (fun sd => sd.length ≤ 2 ∨ ∀ x ∈ sd, x = 0) hptH3
    (fun t ht => by
      by_cases hl : (sleg t).length ≤ 2
      · exact Or.inl hl
      right
      obtain ⟨j, hj, hlt⟩ := not_dom_sp hT ht h2o (by simp; omega)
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
        exact emb_sp_prefix (by simp) fun i hi => by
          match i, hi with | 0, _ => simp; omega
      | [m1, m2], [m1', m2'], _ =>
        simp only [hptH3, PtLe, List.getD_cons_zero] at hle
        exact emb_sp_prefix (by simp) fun i hi => by
          match i, hi with
          | 0, _ => simp; omega
          | 1, _ => simp; omega
      | a :: b :: c :: rest, a' :: b' :: c' :: rest', hP =>
        simp only [hptH3, PtLe, List.getD_cons_succ, List.getD_cons_zero] at hle
        rcases hP with hP | hP
        · simp at hP
        · exact all_zero_emb_sp hP (by simp; omega)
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

noncomputable def modelS3 (o : List Tree) (hT : brm 1 2 ∈ o) (h2o : sp [2, 0] ∈ o) : Model o :=
  spModel o hT [⟨.tri, 1⟩, ⟨.ray, 1⟩, ⟨.ray, 1⟩, ⟨.tok 1, 0⟩]
    (fun sd => sd.length ≤ 1 ∨ ∀ x ∈ sd, x ≤ 1) hptH4
    (fun t ht => by
      by_cases hl : (sleg t).length ≤ 1
      · exact Or.inl hl
      right
      obtain ⟨j, hj, hlt⟩ := not_dom_sp hT ht h2o (by simp; omega)
      simp only [List.length_cons, List.length_nil] at hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp at hlt
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hs : (sleg t).Pairwise (· ≥ ·) := sortD_sorted _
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
        exact emb_sp_prefix (by simp) fun i hi => by
          match i, hi with | 0, _ => simp; omega
      | a :: b :: rest, a' :: b' :: rest', hP, hP' =>
        rcases hP with hP | hP
        · simp at hP
        rcases hP' with hP' | hP'
        · simp at hP'
        by_cases h0 : (a :: b :: rest).sum = 0 <;> by_cases h0' : (a' :: b' :: rest').sum = 0 <;>
          simp only [hptH4, h0, h0', ite_true, ite_false] at hi hle
        · simp only [PtLe, List.getD_cons_succ, List.getD_cons_zero] at hle
          exact all_zero_emb_sp (eq_zero_of_sum_zero h0) (by simp; omega)
        · simp at hi
        · simp at hi
        · simp only [PtLe, List.getD_cons_zero] at hle
          obtain ⟨hl1, hl2⟩ := hle
          refine emb_sp_prefix (by simp at hl1 ⊢; omega) fun i hi' => ?_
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


theorem bound_S1 (o : List Tree) (hT : brm 1 2 ∈ o) (h : sp [1, 1] ∈ o) (seq : List Tree)
    (hc : Continues o seq) : seq.length - 3 ≤ restBound :=
  Nat.le_trans (model_bound (modelS1 o hT h) seq hc) phiH1
theorem bound_S2 (o : List Tree) (hT : brm 1 2 ∈ o) (h : sp [1, 0, 0] ∈ o) (seq : List Tree)
    (hc : Continues o seq) : seq.length - 3 ≤ restBound :=
  Nat.le_trans (model_bound (modelS2 o hT h) seq hc) phiH34
theorem bound_S3 (o : List Tree) (hT : brm 1 2 ∈ o) (h : sp [2, 0] ∈ o) (seq : List Tree)
    (hc : Continues o seq) : seq.length - 3 ≤ restBound :=
  Nat.le_trans (model_bound (modelS3 o hT h) seq hc) phiH34
