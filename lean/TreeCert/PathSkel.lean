import TreeCert.PathKill
import TreeCert.SkelModel

/-!
# Skeleton openings whose paths kill everything else (#28, #30)

Every skeleton tree other than a path contains, for each chain, a path running through it plus one
more vertex (`emb_pth_build`), so a path move cuts every other family. `pathCheck` verifies the
skeleton boxes and the paths-last potential.
-/

open Tree Phase

theorem chainU_leaf : ∀ k, chainU k (node []) = pth k
  | 0 => rfl
  | k + 1 => by rw [chainU, pth, chainU_leaf k]

theorem emb_chainU_self (x : Tree) : ∀ k, Emb x (chainU k x)
  | 0 => Emb.refl x
  | k + 1 => Emb.child (List.mem_singleton.mpr rfl) (emb_chainU_self x k)

theorem emb_pth_chainU : ∀ (k : Nat) (c : Tree) (cs : List Tree), Emb (pth (k + 1)) (chainU k (node (c :: cs)))
  | 0, c, cs => Emb.root (as := [pth 0]) (bs := c :: cs) (fun _ => ⟨0, by simp⟩)
      (fun i j _ => by match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl)
      fun i => by match i with | ⟨0, _⟩ => exact Emb.leaf_emb _
  | k + 1, c, cs => emb_node1 (emb_pth_chainU k c cs)

theorem emb_pth_left {x y : Tree} {k : Nat} (h : Emb (pth k) x) : Emb (pth (k + 1)) (node [x, y]) :=
  Emb.root (as := [pth k]) (bs := [x, y]) (fun _ => ⟨0, by simp⟩)
    (fun i j _ => by match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl)
    fun i => by match i with | ⟨0, _⟩ => exact h

theorem emb_pth_right {x y : Tree} {k : Nat} (h : Emb (pth k) y) : Emb (pth (k + 1)) (node [x, y]) :=
  Emb.root (as := [pth k]) (bs := [x, y]) (fun _ => ⟨1, by simp⟩)
    (fun i j _ => by match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl)
    fun i => by match i with | ⟨0, _⟩ => exact h

/-- In a skeleton tree that is not a path, every chain lies on a path with two more vertices. -/
theorem emb_pth_build : ∀ (s : Shape) (ks : List Nat), ks.length = s.nv → s ≠ .leaf →
    ∀ i, i < s.nv → Emb (pth (ks.getD i 0 + 1)) (build s ks)
  | .leaf, _, _, h, _, _ => absurd rfl h
  | .bin l r, ks, hl, _, i, hi => by
    obtain ⟨k, rest, rfl⟩ : ∃ k rest, ks = k :: rest := by
      cases ks with
      | nil => simp [Shape.nv] at hl; omega
      | cons k rest => exact ⟨k, rest, rfl⟩
    have hsplit : rest = rest.take l.nv ++ rest.drop l.nv := (List.take_append_drop _ _).symm
    generalize ha : rest.take l.nv = a at hsplit
    generalize hb : rest.drop l.nv = b at hsplit
    subst hsplit
    have h1 := congrArg List.length ha
    have h2 := congrArg List.length hb
    simp only [List.length_take, List.length_drop, List.length_append] at h1 h2
    simp only [Shape.nv, List.length_cons, List.length_append] at hl hi
    have hal : a.length = l.nv := by omega
    have hbl : b.length = r.nv := by omega
    rw [build_bin l r k a b hal]
    -- a path into the branch vertex `node [build l a, build r b]` is lifted along the chain
    have up : ∀ y, Emb y (node [build l a, build r b]) → Emb y (chainU k (node [build l a, build r b])) :=
      fun y hy => Emb.trans hy (emb_chainU_self _ k)
    rcases Nat.lt_or_ge i 1 with h0 | h0
    · have : i = 0 := by omega
      subst this
      simpa using emb_pth_chainU k (build l a) [build r b]
    rcases Nat.lt_or_ge (i - 1) l.nv with hl' | hr'
    · -- a chain of the left subtree
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hl'
      rw [getD_cons_append_left k a b (by omega)]
      refine up _ ?_
      by_cases hu : l = .leaf
      · subst hu
        obtain ⟨x, rfl⟩ : ∃ x, a = [x] := by match a, hal with | [x], _ => exact ⟨x, rfl⟩
        have : j = 0 := by simp [Shape.nv] at hl'; omega
        subst this
        simp only [List.getD_cons_zero]
        exact emb_pth_left (by simp only [build, List.headD_cons, chainU_leaf]; exact Emb.refl _)
      · exact Emb.child (by simp) (emb_pth_build l a hal hu j hl')
    · -- a chain of the right subtree
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + a.length := ⟨i - 1 - a.length, by omega⟩
      rw [getD_cons_append_right]
      refine up _ ?_
      by_cases hu : r = .leaf
      · subst hu
        obtain ⟨x, rfl⟩ : ∃ x, b = [x] := by match b, hbl with | [x], _ => exact ⟨x, rfl⟩
        have : j = 0 := by simp [Shape.nv] at hi; omega
        subst this
        simp only [List.getD_cons_zero]
        exact emb_pth_right (by simp only [build, List.headD_cons, chainU_leaf]; exact Emb.refl _)
      · exact Emb.child (by simp) (emb_pth_build r b hbl hu j (by omega))

theorem emb_pth_lift {y : Tree} {n : Nat} (h : Emb (pth n) y) : ∀ k, Emb (pth (n + k)) (chainU k y)
  | 0 => h
  | k + 1 => emb_node1 (emb_pth_lift h k)

/-- A path down the root chain into any other chain, plus one more vertex. -/
theorem emb_pth_root : ∀ (s : Shape) (ks : List Nat), ks.length = s.nv →
    ∀ i, 1 ≤ i → i < s.nv → Emb (pth (ks.getD 0 0 + ks.getD i 0 + 1)) (build s ks)
  | .leaf, _, _, i, h1, hi => by simp [Shape.nv] at hi; omega
  | .bin l r, ks, hl, i, h0, hi => by
    obtain ⟨k, rest, rfl⟩ : ∃ k rest, ks = k :: rest := by
      cases ks with
      | nil => simp [Shape.nv] at hl; omega
      | cons k rest => exact ⟨k, rest, rfl⟩
    have hsplit : rest = rest.take l.nv ++ rest.drop l.nv := (List.take_append_drop _ _).symm
    generalize ha : rest.take l.nv = a at hsplit
    generalize hb : rest.drop l.nv = b at hsplit
    subst hsplit
    have h1 := congrArg List.length ha
    have h2 := congrArg List.length hb
    simp only [List.length_take, List.length_drop, List.length_append] at h1 h2
    simp only [Shape.nv, List.length_cons, List.length_append] at hl hi
    have hal : a.length = l.nv := by omega
    have hbl : b.length = r.nv := by omega
    rw [build_bin l r k a b hal]
    simp only [List.getD_cons_zero]
    suffices core : Emb (pth ((k :: (a ++ b)).getD i 0 + 1)) (node [build l a, build r b]) by
      have := emb_pth_lift core k
      rwa [show (k :: (a ++ b)).getD i 0 + 1 + k = k + (k :: (a ++ b)).getD i 0 + 1 by omega] at this
    rcases Nat.lt_or_ge (i - 1) l.nv with hl' | hr'
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hl'
      rw [getD_cons_append_left k a b (by omega)]
      by_cases hu : l = .leaf
      · subst hu
        obtain ⟨x, rfl⟩ : ∃ x, a = [x] := by match a, hal with | [x], _ => exact ⟨x, rfl⟩
        have : j = 0 := by simp [Shape.nv] at hl'; omega
        subst this
        simp only [List.getD_cons_zero]
        exact emb_pth_left (by simp only [build, List.headD_cons, chainU_leaf]; exact Emb.refl _)
      · exact Emb.child (by simp) (emb_pth_build l a hal hu j hl')
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + a.length := ⟨i - 1 - a.length, by omega⟩
      rw [getD_cons_append_right]
      by_cases hu : r = .leaf
      · subst hu
        obtain ⟨x, rfl⟩ : ∃ x, b = [x] := by match b, hbl with | [x], _ => exact ⟨x, rfl⟩
        have : j = 0 := by simp [Shape.nv] at hi; omega
        subst this
        simp only [List.getD_cons_zero]
        exact emb_pth_right (by simp only [build, List.headD_cons, chainU_leaf]; exact Emb.refl _)
      · exact Emb.child (by simp) (emb_pth_build r b hbl hu j (by omega))

/-- Families a path cuts: rays with offset ≤ 4, triangles with offset ≤ 1, tokens, and quadrants
with offset ≤ 1 whose first free chain is the root chain. -/
def boxOK (b : Box) : Bool :=
  match b.fspec.kind with
  | .ray => decide (b.fspec.off ≤ 4)
  | .tri => decide (b.fspec.off ≤ 1)
  | .tok _ => true
  | .quad => decide (b.fspec.off ≤ 1) && b.fr.head? == some 0

theorem boxOK_spec {b : Box} (h : boxOK b = true) :
    (b.fspec.kind = .ray ∧ b.fspec.off ≤ 4) ∨ (b.fspec.kind = .tri ∧ b.fspec.off ≤ 1) ∨
      (∃ k, b.fspec.kind = .tok k) ∨ (b.fspec.kind = .quad ∧ b.fspec.off ≤ 1) := by
  unfold boxOK at h
  split at h <;> rename_i hk <;> simp_all

theorem boxOK_quad {b : Box} (h : boxOK b = true) (hq : b.fspec.kind = .quad) : b.fr.head? = some 0 := by
  unfold boxOK at h
  rw [hq] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

def pathCheck (o : List Tree) (C L : Nat) (boxes : List Box) (pk : Nat) : Bool :=
  deadAt o L && skelCovered o C L boxes && boxes.all (Box.wf C) &&
    (match boxes[pk]? with
      | some b => b.shape == .leaf && b.fr == [0] && b.base == [0]
      | none => false) &&
    (List.range boxes.length).all (fun i => i == pk ||
      (boxOK (boxes.getD i dummyBox) && ((boxes.getD i dummyBox).shape != .leaf ||
        (boxes.getD i dummyBox).fr.isEmpty))) &&
    decide (phi2 (initSt2 (boxes.map Box.fspec) pk) true 7 ≤ restBound)

theorem pathCheck_spec {o : List Tree} {C L : Nat} {boxes : List Box} {pk : Nat}
    (hc : pathCheck o C L boxes pk = true) :
    deadAt o L = true ∧ skelCovered o C L boxes = true ∧ boxes.all (Box.wf C) = true ∧
      (∃ h : pk < boxes.length, (boxes[pk]'h).shape = .leaf ∧ (boxes[pk]'h).fr = [0] ∧ (boxes[pk]'h).base = [0]) ∧
      (∀ i, i < boxes.length → i ≠ pk → boxOK (boxes.getD i dummyBox) = true ∧
        ((boxes.getD i dummyBox).shape ≠ .leaf ∨ (boxes.getD i dummyBox).fr = [])) ∧
      phi2 (initSt2 (boxes.map Box.fspec) pk) true 7 ≤ restBound := by
  unfold pathCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
  refine ⟨h1, h2, h3, ?_, ?_, h6⟩
  · cases e : boxes[pk]? with
    | none => rw [e] at h4; simp at h4
    | some b =>
      rw [e] at h4
      simp only [Bool.and_eq_true, beq_iff_eq] at h4
      have hlt : pk < boxes.length := by
        rw [List.getElem?_eq_some_iff] at e; exact e.1
      refine ⟨hlt, ?_⟩
      rw [List.getElem?_eq_getElem hlt] at e
      simp only [Option.some.injEq] at e
      rw [e]; exact ⟨h4.1.1, h4.1.2, h4.2⟩
  · intro i hi hne
    have := (List.all_eq_true.mp h5) i (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
      List.isEmpty_iff] at this
    exact this

theorem skel_path_info {C : Nat} {boxes : List Box} {pk : Nat} {t : Tree}
    (hlt : pk < boxes.length) (hs : (boxes[pk]'hlt).shape = .leaf) (hf : (boxes[pk]'hlt).fr = [0])
    {b : Box} {k : Nat} {s : Shape} {ks : List Nat} (h : SkInfo C boxes t b k s ks)
    (hi : (skPt C boxes t).1 = pk) : Equiv t (pth ((skPt C boxes t).2.1 - 1)) := by
  rw [skPt_fst h] at hi
  subst hi
  have hb := h.hb
  have hsh : s = .leaf := by rw [← h.shape, ← hb, hs]
  subst hsh
  obtain ⟨x, rfl⟩ : ∃ x, ks = [x] := by
    have := h.len
    match ks, this with | [x], _ => exact ⟨x, rfl⟩
  have hfr : b.fr = [0] := by rw [← hb, hf]
  rw [skPt_eq h, hfr]
  have := h.equiv
  simp only [build, List.headD_cons, chainU_leaf] at this
  simpa using this

noncomputable def skelPModel (o : List Tree) (hT : T1s ∈ o) (C L : Nat) (hL : 1 ≤ L) (boxes : List Box)
    (pk : Nat) (hc : pathCheck o C L boxes pk = true) : PModel o :=
  have spec := pathCheck_spec hc
  { m := skelModel o hT C L hL boxes spec.1 spec.2.1 spec.2.2.1
    pk := pk
    hpk := by
      obtain ⟨hlt, hs, hf, hb⟩ := spec.2.2.2.1
      show (boxes.map Box.fspec).getD pk dfltFam = _
      rw [fams_getD hlt]
      simp [Box.fspec, Box.off, hs, hf, hb, Shape.nv]
    path_le := fun t ht hi => by
      obtain ⟨b, k, s, ks, h⟩ := skInfo hT hL spec.1 spec.2.1 spec.2.2.1 ht
      obtain ⟨hlt, hs, hf, -⟩ := spec.2.2.2.1
      exact (skel_path_info hlt hs hf h hi).1
    path_ge := fun t ht hi => by
      obtain ⟨b, k, s, ks, h⟩ := skInfo hT hL spec.1 spec.2.1 spec.2.2.1 ht
      obtain ⟨hlt, hs, hf, -⟩ := spec.2.2.2.1
      exact (skel_path_info hlt hs hf h hi).2.1
    kill := fun t ht hne => by
      obtain ⟨b, k, s, ks, h⟩ := skInfo hT hL spec.1 spec.2.1 spec.2.2.1 ht
      have hne' : (skPt C boxes t).1 ≠ pk := hne
      have hk : k ≠ pk := by rw [skPt_fst h] at hne'; exact hne'
      have hgd : boxes.getD k dummyBox = b := by rw [List.getD_of_lt' dummyBox h.hk, h.hb]
      have hcase := spec.2.2.2.2.1 k h.hk hk
      rw [hgd] at hcase
      obtain ⟨hbok, hcase⟩ := hcase
      have hfs : (boxes.map Box.fspec).getD (skPt C boxes t).1 dfltFam = b.fspec := by
        rw [skPt_fst h, fams_getD h.hk, h.hb]
      have hqd : ¬ b.isTri = true → b.fr.length = 2 → b.fr.head? = some 0 := fun hn hl =>
        boxOK_quad hbok (by unfold Box.fspec; rw [hl]; simp [hn])
      show Emb (pth (killLen ((boxes.map Box.fspec).getD (skPt C boxes t).1 dfltFam).kind (skPt C boxes t))) t
      rw [hfs]
      refine Emb.trans ?_ h.equiv.2.1
      rw [skPt_eq h]
      have hfl := h.frlen
      have hok := h.frok
      have hnd := h.nodup
      unfold Box.fspec
      generalize hfr : b.fr = fr at hcase hfl hok hnd hqd ⊢
      match fr, hfl, hok, hnd with
      | [], _, _, _ => exact Emb.leaf_emb _
      | [i], _, hok, _ =>
        have hs : s ≠ .leaf := by
          rcases hcase with hc | hc
          · rw [← h.shape]; exact hc
          · simp at hc
        exact emb_pth_build s ks h.len hs i (hok i (by simp)).1
      | [i, j], _, hok, hnd =>
        have hs : s ≠ .leaf := by
          rcases hcase with hc | hc
          · rw [← h.shape]; exact hc
          · simp at hc
        show Emb (pth (killLen (if b.isTri then (⟨.tri, b.off⟩ : FSpec) else ⟨.quad, b.off⟩).kind
          (k, ks.getD i 0 + 1, ks.getD j 0 + 1))) (build s ks)
        by_cases htri : b.isTri = true
        · rw [ite_eq_left htri]
          exact emb_pth_build s ks h.len hs i (hok i (by simp)).1
        · rw [ite_eq_right htri]
          have hi0 : i = 0 := by simpa using hqd htri rfl
          subst hi0
          have hj : j ≠ 0 := fun e => by subst e; simp at hnd
          show Emb (pth (ks.getD 0 0 + 1 + (ks.getD j 0 + 1) - 1)) (build s ks)
          rw [show ks.getD 0 0 + 1 + (ks.getD j 0 + 1) - 1 = ks.getD 0 0 + ks.getD j 0 + 1 by omega]
          exact emb_pth_root s ks h.len j (by omega) (hok j (by simp)).1
      | _ :: _ :: _ :: _, hfl, _, _ => simp at hfl
    kinds := fun i hi => by
      suffices key : ((boxes.map Box.fspec).getD i dfltFam).kind = .ray ∧
          ((boxes.map Box.fspec).getD i dfltFam).off ≤ 4 ∨
          ((boxes.map Box.fspec).getD i dfltFam).kind = .tri ∧ ((boxes.map Box.fspec).getD i dfltFam).off ≤ 1 ∨
          (∃ k, ((boxes.map Box.fspec).getD i dfltFam).kind = .tok k) ∨
          ((boxes.map Box.fspec).getD i dfltFam).kind = .quad ∧ ((boxes.map Box.fspec).getD i dfltFam).off ≤ 1
          from key
      by_cases hlt : i < boxes.length
      · rw [fams_getD hlt]
        have := (spec.2.2.2.2.1 i hlt hi).1
        rw [List.getD_of_lt' dummyBox hlt] at this
        exact boxOK_spec this
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hlt)]
        exact Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)) }

theorem path_skel_bound (o : List Tree) (hT : T1s ∈ o) (C L : Nat) (hL : 1 ≤ L) (boxes : List Box)
    (pk : Nat) (hc : pathCheck o C L boxes pk = true) (seq : List Tree) (h : Continues o seq) :
    seq.length - 3 ≤ restBound :=
  Nat.le_trans (pmodel_bound (skelPModel o hT C L hL boxes pk hc) seq h) (pathCheck_spec hc).2.2.2.2.2
