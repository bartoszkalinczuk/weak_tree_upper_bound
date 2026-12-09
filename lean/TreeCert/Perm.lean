import TreeCert.Lemma1

/-!
# Reordering children

`emb_of_perm`: if the children lists are permutations of each other, the trees embed into each
other. `emb_of_sublist`: dropping children gives an embedded tree.
-/

open Tree

/-- An injective index map sending each element to an equal one. -/
def IdxInj (as bs : List Tree) : Prop :=
  ∃ f : Fin as.length → Fin bs.length, (∀ i j, f i = f j → i = j) ∧ ∀ i, bs.get (f i) = as.get i

theorem IdxInj.emb {as bs : List Tree} (h : IdxInj as bs) : Emb (node as) (node bs) := by
  obtain ⟨f, inj, hf⟩ := h
  exact Emb.root f inj fun i => by rw [hf i]; exact Emb.refl _

theorem IdxInj.cons {as bs : List Tree} (x : Tree) (h : IdxInj as bs) : IdxInj (x :: as) (x :: bs) := by
  obtain ⟨f, inj, hf⟩ := h
  refine ⟨fun i => match i with
    | ⟨0, _⟩ => ⟨0, by simp⟩
    | ⟨k + 1, hk⟩ => ⟨(f ⟨k, by simpa using hk⟩).val + 1, by simp⟩, ?_, ?_⟩
  · intro i j e
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨k + 1, _⟩ => simp at e
    | ⟨k + 1, _⟩, ⟨0, _⟩ => simp at e
    | ⟨k + 1, hk⟩, ⟨l + 1, hl⟩ =>
      simp only [Fin.mk.injEq, Nat.add_right_cancel_iff] at e
      have := inj ⟨k, by simpa using hk⟩ ⟨l, by simpa using hl⟩ (Fin.ext e)
      simp only [Fin.mk.injEq] at this
      exact Fin.ext (by simp [this])
  · intro i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨k + 1, hk⟩ =>
      have := hf ⟨k, by simpa using hk⟩
      simp only [List.get_eq_getElem, List.getElem_cons_succ] at this ⊢
      exact this

theorem IdxInj.skip {as bs : List Tree} (x : Tree) (h : IdxInj as bs) : IdxInj as (x :: bs) := by
  obtain ⟨f, inj, hf⟩ := h
  refine ⟨fun i => ⟨(f i).val + 1, by simp⟩, fun i j e => inj i j (Fin.ext (by simpa using e)), fun i => ?_⟩
  have := hf i
  simp only [List.get_eq_getElem, List.getElem_cons_succ] at this ⊢
  exact this

theorem IdxInj.refl (as : List Tree) : IdxInj as as :=
  ⟨fun i => i, fun _ _ h => h, fun _ => rfl⟩

theorem IdxInj.trans {as bs cs : List Tree} (h1 : IdxInj as bs) (h2 : IdxInj bs cs) : IdxInj as cs := by
  obtain ⟨f, fi, hf⟩ := h1
  obtain ⟨g, gi, hg⟩ := h2
  exact ⟨fun i => g (f i), fun i j e => fi i j (gi _ _ e), fun i => by rw [hg, hf]⟩

theorem IdxInj.swap (x y : Tree) (l : List Tree) : IdxInj (y :: x :: l) (x :: y :: l) := by
  refine ⟨fun i => match i with
    | ⟨0, _⟩ => ⟨1, by simp⟩
    | ⟨1, _⟩ => ⟨0, by simp⟩
    | ⟨k + 2, hk⟩ => ⟨k + 2, by simpa using hk⟩, ?_, ?_⟩
  · intro i j e
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => simp at e
    | ⟨1, _⟩, ⟨0, _⟩ => simp at e
    | ⟨0, _⟩, ⟨k + 2, _⟩ => simp [Fin.ext_iff] at e
    | ⟨1, _⟩, ⟨k + 2, _⟩ => simp [Fin.ext_iff] at e
    | ⟨k + 2, _⟩, ⟨0, _⟩ => simp [Fin.ext_iff] at e
    | ⟨k + 2, _⟩, ⟨1, _⟩ => simp [Fin.ext_iff] at e
    | ⟨k + 2, _⟩, ⟨l + 2, _⟩ => simp at e; exact Fin.ext (by simp [e])
  · intro i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, _⟩ => rfl

theorem idxInj_of_perm {as bs : List Tree} (h : as.Perm bs) : IdxInj as bs := by
  induction h with
  | nil => exact IdxInj.refl []
  | cons x _ ih => exact ih.cons x
  | swap x y l => exact IdxInj.swap x y l
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem idxInj_of_sublist {as bs : List Tree} (h : as.Sublist bs) : IdxInj as bs := by
  induction h with
  | slnil => exact IdxInj.refl []
  | cons x _ ih => exact ih.skip x
  | cons_cons x _ ih => exact ih.cons x

theorem emb_of_perm {as bs : List Tree} (h : as.Perm bs) : Emb (node as) (node bs) :=
  (idxInj_of_perm h).emb

theorem emb_of_sublist {as bs : List Tree} (h : as.Sublist bs) : Emb (node as) (node bs) :=
  (idxInj_of_sublist h).emb

theorem size_of_perm {as bs : List Tree} (h : as.Perm bs) : (node as).size = (node bs).size := by
  rw [Tree.size_node, Tree.size_node, (h.map Tree.size).sum_nat]

theorem equiv_of_perm {as bs : List Tree} (h : as.Perm bs) : Equiv (node as) (node bs) :=
  ⟨emb_of_perm h, emb_of_perm h.symm, size_of_perm h⟩
