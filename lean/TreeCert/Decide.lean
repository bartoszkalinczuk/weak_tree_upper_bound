import TreeCert.Tree

/-!
# Deciding embedding for concrete trees, and transitivity

`decEmb a b` tries "into a child" and then every injective assignment of the children of `a` to
children of `b` (lists of distinct indices). `decEmb_iff : decEmb a b = true ↔ Emb a b`.
-/

open Tree

/-- All lists of `k` distinct indices below `m`. -/
def injections : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, m => (injections k m).flatMap fun f =>
      (List.range m).filterMap fun j => if j ∈ f then none else some (f ++ [j])

theorem mem_injections : ∀ (k m : Nat) (f : List Nat),
    f ∈ injections k m ↔ f.length = k ∧ f.Nodup ∧ ∀ x ∈ f, x < m
  | 0, m, f => by
    simp only [injections, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -, -⟩; exact List.eq_nil_of_length_eq_zero h
  | k + 1, m, f => by
    simp only [injections, List.mem_flatMap, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨g, hg, j, hj, hf⟩
      rw [mem_injections k m g] at hg
      split at hf
      · cases hf
      · cases hf
        rename_i hjg
        refine ⟨by simp [hg.1], ?_, ?_⟩
        · rw [List.nodup_append]
          exact ⟨hg.2.1, by simp, by simp; intro a ha e; subst e; exact hjg ha⟩
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hg.2.2 x hx
          · exact hj
    · rintro ⟨hlen, hnd, hlt⟩
      obtain ⟨g, j, rfl⟩ : ∃ g j, f = g ++ [j] := by
        have : f ≠ [] := by intro h; simp [h] at hlen
        exact ⟨f.dropLast, f.getLast this, (List.dropLast_concat_getLast this).symm⟩
      rw [List.nodup_append] at hnd
      refine ⟨g, (mem_injections k m g).mpr ⟨by simpa using hlen, hnd.1, fun x hx => hlt x (by simp [hx])⟩,
        j, hlt j (by simp), ?_⟩
      have : j ∉ g := fun h => by
        have := hnd.2.2 j h j (by simp)
        exact this rfl
      simp [this]

theorem List.getD_of_lt' {α : Type} {l : List α} {i : Nat} (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem nodup_ofFn_of_inj {n : Nat} (g : Fin n → Nat) (inj : ∀ i j, g i = g j → i = j) :
    (List.ofFn g).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  simp only [List.getElem_ofFn] at heq
  have := inj _ _ heq
  simp only [Fin.mk.injEq] at this
  omega

def decEmb : Tree → Tree → Bool
  | node as, node bs =>
    bs.attach.any (fun ⟨c, _⟩ => decEmb (node as) c) ||
    (injections as.length bs.length).any fun f =>
      (List.finRange as.length).all fun i =>
        if h : f.getD i 0 < bs.length then decEmb (as.get i) (bs.get ⟨_, h⟩) else false
termination_by a b => sizeOf a + sizeOf b
decreasing_by
  · have := List.sizeOf_lt_of_mem ‹_ ∈ bs›
    simp_wf
    try simp only [Tree.node.sizeOf_spec] at *
    omega
  · have h1 := List.sizeOf_lt_of_mem (List.get_mem as i)
    have h2 := List.sizeOf_lt_of_mem (List.get_mem bs ⟨_, h⟩)
    simp_wf
    simp only [Tree.node.sizeOf_spec, List.get_eq_getElem, List.getD_eq_getElem?_getD] at *
    omega

theorem decEmb_iff : ∀ (a b : Tree), decEmb a b = true ↔ Emb a b
  | node as, node bs => by
    rw [decEmb]
    simp only [Bool.or_eq_true, List.any_eq_true, List.all_eq_true]
    constructor
    · rintro (⟨⟨c, hc⟩, -, h⟩ | ⟨f, hf, h⟩)
      · have := List.sizeOf_lt_of_mem hc
        exact Emb.child hc ((decEmb_iff (node as) c).mp h)
      · rw [mem_injections] at hf
        obtain ⟨hlen, hnd, hlt⟩ := hf
        have hbound : ∀ i : Fin as.length, f.getD i 0 < bs.length := fun i => by
          have hi : i.val < f.length := by omega
          rw [List.getD_of_lt' _ hi]
          exact hlt _ (List.getElem_mem hi)
        refine Emb.root (fun i => ⟨f.getD i 0, hbound i⟩) ?_ ?_
        · intro i j hij
          simp only [Fin.mk.injEq] at hij
          have hi : i.val < f.length := by omega
          have hj : j.val < f.length := by omega
          rw [List.getD_of_lt' _ hi, List.getD_of_lt' _ hj] at hij
          apply Fin.ext
          rcases Nat.lt_trichotomy i.val j.val with c | c | c
          · exact absurd hij (List.Pairwise.rel_getElem_of_lt hi hj hnd c)
          · exact c
          · exact absurd hij.symm (List.Pairwise.rel_getElem_of_lt hj hi hnd c)
        · intro i
          have hi := h i (List.mem_finRange i)
          rw [dite_cond_eq_true (eq_true (hbound i))] at hi
          have := List.sizeOf_lt_of_mem (List.get_mem as i)
          have := List.sizeOf_lt_of_mem (List.get_mem bs ⟨_, hbound i⟩)
          exact (decEmb_iff _ _).mp hi
    · intro he
      cases he with
      | child hc h =>
        rename_i c
        have := List.sizeOf_lt_of_mem hc
        exact Or.inl ⟨⟨c, hc⟩, List.mem_attach _ _, (decEmb_iff (node as) c).mpr h⟩
      | root f inj h =>
        refine Or.inr ⟨List.ofFn fun i => (f i).val, ?_, ?_⟩
        · rw [mem_injections]
          refine ⟨by simp, ?_, ?_⟩
          · exact nodup_ofFn_of_inj _ fun i j hij => inj i j (Fin.ext hij)
          · intro x hx
            rw [List.mem_ofFn] at hx
            obtain ⟨i, rfl⟩ := hx
            exact (f i).isLt
        · intro i _
          have hg : (List.ofFn fun i => (f i).val).getD i 0 = (f i).val := by
            rw [List.getD_of_lt' _ (by simp)]
            simp
          have hb : (List.ofFn fun i => (f i).val).getD i 0 < bs.length := by rw [hg]; exact (f i).isLt
          rw [dite_cond_eq_true (eq_true hb)]
          have := List.sizeOf_lt_of_mem (List.get_mem as i)
          have := List.sizeOf_lt_of_mem (List.get_mem bs (f i))
          have e : (⟨_, hb⟩ : Fin bs.length) = f i := Fin.ext hg
          rw [e]
          exact (decEmb_iff _ _).mpr (h i)
termination_by a b => sizeOf a + sizeOf b
decreasing_by
  all_goals
    simp_wf
    try simp only [Tree.node.sizeOf_spec, List.get_eq_getElem, List.getD_eq_getElem?_getD] at *
    omega

/-- Inf-embedding is transitive. -/
theorem Emb.trans {a b c : Tree} (hab : Emb a b) (hbc : Emb b c) : Emb a c := by
  induction hbc generalizing a with
  | child hc _ ih => exact Emb.child hc (ih hab)
  | root f inj h ih =>
    rename_i bs cs
    cases hab with
    | child hm hb =>
      obtain ⟨j, rfl⟩ := List.get_of_mem hm
      exact Emb.child (List.get_mem _ _) (ih j hb)
    | root g ginj hg =>
      exact Emb.root (fun i => f (g i)) (fun i j e => ginj i j (inj _ _ e)) fun i => ih _ (hg i)

/-! ## Decidable equality of trees -/

mutual
def Tree.beqT : Tree → Tree → Bool
  | node as, node bs => Tree.beqL as bs
def Tree.beqL : List Tree → List Tree → Bool
  | [], [] => true
  | a :: as, b :: bs => Tree.beqT a b && Tree.beqL as bs
  | _, _ => false
end

mutual
theorem Tree.beqT_iff : ∀ a b : Tree, Tree.beqT a b = true ↔ a = b
  | node as, node bs => by
    rw [Tree.beqT, Tree.beqL_iff as bs]
    exact ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
theorem Tree.beqL_iff : ∀ as bs : List Tree, Tree.beqL as bs = true ↔ as = bs
  | [], [] => by simp [Tree.beqL]
  | [], _ :: _ => by simp [Tree.beqL]
  | _ :: _, [] => by simp [Tree.beqL]
  | a :: as, b :: bs => by
    rw [Tree.beqL, Bool.and_eq_true, Tree.beqT_iff a b, Tree.beqL_iff as bs]
    simp
end

instance : DecidableEq Tree := fun a b => decidable_of_iff _ (Tree.beqT_iff a b)
