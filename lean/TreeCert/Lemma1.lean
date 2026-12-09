import TreeCert.Openings

/-!
# Lemma 1: the trees left by Giroux's first two trees

`pth k` is the path with `k + 1` vertices; `vee s x y` has a stem of `s + 1` vertices whose last
vertex carries the legs `pth x`, `pth y` (so `s + x + y + 3` vertices). Coordinatewise order implies
embedding, and every tree avoiding `(()()())` and `((()())())` is equivalent (embeds both ways) to
a path or to a `vee` with `y ≤ x`, of the same size.
-/

open Tree

theorem Emb.refl : ∀ t : Tree, Emb t t
  | node cs => Emb.root (fun i => i) (fun _ _ h => h) fun i => by
      have := List.sizeOf_lt_of_mem (List.get_mem cs i)
      exact Emb.refl (cs.get i)
termination_by t => sizeOf t
decreasing_by simp_wf; simp only [List.get_eq_getElem] at *; omega

def pth : Nat → Tree
  | 0 => node []
  | k + 1 => node [pth k]

def vee : Nat → Nat → Nat → Tree
  | 0, x, y => node [pth x, pth y]
  | s + 1, x, y => node [vee s x y]

def leafT : Tree := Tree.leaf
def cherry : Tree := node [leafT, leafT]
def T1 : Tree := node [leafT, leafT, leafT]
def T2 : Tree := node [cherry, leafT]

theorem emb_node1 {a b : Tree} (h : Emb a b) : Emb (node [a]) (node [b]) :=
  Emb.root (as := [a]) (bs := [b]) (fun i => i) (fun _ _ e => e) fun i => by
    match i with | ⟨0, _⟩ => exact h

theorem emb_node2 {a1 a2 b1 b2 : Tree} (h1 : Emb a1 b1) (h2 : Emb a2 b2) :
    Emb (node [a1, a2]) (node [b1, b2]) :=
  Emb.root (as := [a1, a2]) (bs := [b1, b2]) (fun i => i) (fun _ _ e => e) fun i => by
    match i with
    | ⟨0, _⟩ => exact h1
    | ⟨1, _⟩ => exact h2

theorem emb_node2_swap {a1 a2 b1 b2 : Tree} (h1 : Emb a1 b2) (h2 : Emb a2 b1) :
    Emb (node [a1, a2]) (node [b1, b2]) :=
  Emb.root (as := [a1, a2]) (bs := [b1, b2]) (fun i => ⟨1 - i.val, by have := i.isLt; simp at this ⊢; omega⟩)
    (fun i j e => by
      simp only [Fin.mk.injEq] at e
      have := i.isLt; have := j.isLt
      simp only [List.length_cons, List.length_nil] at *
      exact Fin.ext (by omega))
    fun i => by
      match i with
      | ⟨0, _⟩ => exact h1
      | ⟨1, _⟩ => exact h2

theorem emb_pth : ∀ {k k' : Nat}, k ≤ k' → Emb (pth k) (pth k')
  | 0, 0, _ => Emb.refl _
  | 0, k' + 1, _ => Emb.leaf_emb _
  | k + 1, 0, h => absurd h (by omega)
  | k + 1, k' + 1, h => emb_node1 (emb_pth (by omega))

theorem emb_vee_same : ∀ (s : Nat) {x y x' y' : Nat}, x ≤ x' → y ≤ y' → Emb (vee s x y) (vee s x' y')
  | 0, _, _, _, _, hx, hy => emb_node2 (emb_pth hx) (emb_pth hy)
  | s + 1, _, _, _, _, hx, hy => emb_node1 (emb_vee_same s hx hy)

theorem emb_vee : ∀ {s s' x y x' y' : Nat}, s ≤ s' → x ≤ x' → y ≤ y' → Emb (vee s x y) (vee s' x' y')
  | s, s', x, y, x', y', hs, hx, hy => by
    induction s' with
    | zero => have : s = 0 := by omega
              subst this; exact emb_vee_same 0 hx hy
    | succ k ih =>
      rcases Nat.lt_or_ge s (k + 1) with h | h
      · exact Emb.child (cs := [vee k x' y']) (List.mem_singleton.mpr rfl) (ih (by omega))
      · have : s = k + 1 := by omega
        subst this; exact emb_vee_same (k + 1) hx hy

theorem size_pth : ∀ k, (pth k).size = k + 1
  | 0 => by simp [pth, Tree.size_node]
  | k + 1 => by rw [pth, Tree.size_node]; simp [size_pth k]; omega

theorem size_vee : ∀ s x y, (vee s x y).size = s + x + y + 3
  | 0, x, y => by rw [vee, Tree.size_node]; simp [size_pth]; omega
  | s + 1, x, y => by rw [vee, Tree.size_node]; simp [size_vee s x y]; omega

/-- Mutual embedding with the same number of vertices. -/
def Equiv (a b : Tree) : Prop := Emb a b ∧ Emb b a ∧ a.size = b.size

theorem cherry_le {cs : List Tree} (h : 2 ≤ cs.length) : Emb cherry (node cs) := by
  obtain ⟨c1, c2, rest, rfl⟩ : ∃ c1 c2 rest, cs = c1 :: c2 :: rest := by
    match cs, h with
    | c1 :: c2 :: rest, _ => exact ⟨c1, c2, rest, rfl⟩
  exact Emb.root (as := [leafT, leafT]) (bs := c1 :: c2 :: rest) (fun i => ⟨i.val, by
      have := i.isLt; simp only [List.length_cons, List.length_nil] at this ⊢; omega⟩)
    (fun i j e => Fin.ext (by simpa using e)) fun i => by
      match i with
      | ⟨0, _⟩ => exact Emb.leaf_emb _
      | ⟨1, _⟩ => exact Emb.leaf_emb _

theorem T1_le {cs : List Tree} (h : 3 ≤ cs.length) : Emb T1 (node cs) :=
  Emb.root (as := [leafT, leafT, leafT]) (bs := cs) (fun i => ⟨i.val, by
      have := i.isLt; simp only [List.length_cons, List.length_nil] at this; omega⟩)
    (fun i j e => Fin.ext (by simpa using e)) fun i => by
      match i with
      | ⟨0, _⟩ => exact Emb.leaf_emb _
      | ⟨1, _⟩ => exact Emb.leaf_emb _
      | ⟨2, _⟩ => exact Emb.leaf_emb _

/-- A tree without a cherry is a path. -/
theorem path_of_no_cherry : ∀ t : Tree, ¬ Emb cherry t → ∃ k, Equiv t (pth k)
  | node [], _ => ⟨0, Emb.refl _, Emb.refl _, rfl⟩
  | node [c], h => by
    have hc : ¬ Emb cherry c := fun e => h (Emb.child (List.mem_singleton.mpr rfl) e)
    obtain ⟨k, h1, h2, h3⟩ := path_of_no_cherry c hc
    refine ⟨k + 1, emb_node1 h1, emb_node1 h2, ?_⟩
    rw [pth, Tree.size_node, Tree.size_node]; simp [h3]
  | node (c1 :: c2 :: rest), h => absurd (cherry_le (by simp)) h

theorem lemma1 : ∀ t : Tree, ¬ Emb T1 t → ¬ Emb T2 t →
    (∃ k, Equiv t (pth k)) ∨ ∃ s x y, y ≤ x ∧ Equiv t (vee s x y)
  | node [], _, _ => Or.inl ⟨0, Emb.refl _, Emb.refl _, rfl⟩
  | node [c], h1, h2 => by
    have hc1 : ¬ Emb T1 c := fun e => h1 (Emb.child (List.mem_singleton.mpr rfl) e)
    have hc2 : ¬ Emb T2 c := fun e => h2 (Emb.child (List.mem_singleton.mpr rfl) e)
    rcases lemma1 c hc1 hc2 with ⟨k, e1, e2, e3⟩ | ⟨s, x, y, hxy, e1, e2, e3⟩
    · refine Or.inl ⟨k + 1, emb_node1 e1, emb_node1 e2, ?_⟩
      rw [pth, Tree.size_node, Tree.size_node]; simp [e3]
    · refine Or.inr ⟨s + 1, x, y, hxy, emb_node1 e1, emb_node1 e2, ?_⟩
      rw [vee, Tree.size_node, Tree.size_node]; simp [e3]
  | node [c1, c2], _, h2 => by
    have n1 : ¬ Emb cherry c1 := fun e => h2 (emb_node2 e (Emb.leaf_emb c2))
    have n2 : ¬ Emb cherry c2 := fun e => h2 (emb_node2_swap e (Emb.leaf_emb c1))
    obtain ⟨x1, a1, b1, s1⟩ := path_of_no_cherry c1 n1
    obtain ⟨x2, a2, b2, s2⟩ := path_of_no_cherry c2 n2
    right
    have hsz : (node [c1, c2]).size = 0 + max x1 x2 + min x1 x2 + 3 := by
      rw [Tree.size_node]; simp [s1, s2, size_pth]; omega
    rcases Nat.le_total x2 x1 with h | h
    · refine ⟨0, x1, x2, h, emb_node2 a1 a2, emb_node2 b1 b2, ?_⟩
      rw [hsz, size_vee]; omega
    · refine ⟨0, x2, x1, h, emb_node2_swap a1 a2, emb_node2_swap b2 b1, ?_⟩
      rw [hsz, size_vee]; omega
  | node (c1 :: c2 :: c3 :: rest), h1, _ => absurd (T1_le (by simp)) h1

theorem Equiv.trans3 {t t' a a' : Tree} (h : Equiv t a) (h' : Equiv t' a') (e : Emb a a') : Emb t t' :=
  Emb.trans h.1 (Emb.trans e h'.2.1)
