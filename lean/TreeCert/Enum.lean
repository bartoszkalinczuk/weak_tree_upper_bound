import TreeCert.Decide

/-!
# All (ordered) trees of a given size

`treesOfSize n` lists every tree with `n` vertices (children in every order), `forests n` every list
of trees with `n` vertices in total. Completeness: `mem_treesOfSize : t ∈ treesOfSize t.size`.
-/

open Tree

theorem Tree.size_node (cs : List Tree) : (node cs).size = 1 + (cs.map Tree.size).sum := by
  rw [Tree.size]
  congr 1
  rw [List.map_attach_eq_pmap]
  simp

theorem Tree.size_pos (t : Tree) : 0 < t.size := by
  cases t; rw [Tree.size_node]; omega

mutual
def treesOfSize : Nat → List Tree
  | 0 => []
  | n + 1 => (forests n).map node
termination_by n => 2 * n

def forests : Nat → List (List Tree)
  | 0 => [[]]
  | n + 1 => (List.range (n + 1)).attach.flatMap fun ⟨j, hj⟩ =>
      -- first tree of size j + 1, rest of total size n - j
      (treesOfSize (j + 1)).flatMap fun t => (forests (n - j)).map (t :: ·)
termination_by n => 2 * n + 1
decreasing_by
  all_goals (have := List.mem_range.mp hj; simp_wf; omega)
end

theorem mem_forests_treesOfSize :
    ∀ n, (∀ t : Tree, t.size = n → t ∈ treesOfSize n) ∧
      (∀ cs : List Tree, (cs.map Tree.size).sum = n → cs ∈ forests n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hT : ∀ t : Tree, t.size = n → t ∈ treesOfSize n := by
      intro t ht
      cases t with
      | node cs =>
        rw [Tree.size_node] at ht
        cases n with
        | zero => omega
        | succ m =>
          rw [treesOfSize]
          exact List.mem_map.mpr ⟨cs, (ih m (by omega)).2 cs (by omega), rfl⟩
    refine ⟨hT, ?_⟩
    intro cs hcs
    cases cs with
    | nil =>
      simp at hcs; subst hcs; simp [forests]
    | cons c cs =>
      simp only [List.map_cons, List.sum_cons] at hcs
      have hc := Tree.size_pos c
      have hcle : c.size ≤ n := by omega
      cases n with
      | zero => omega
      | succ m =>
        rw [forests]
        simp only [List.mem_flatMap, List.mem_map]
        refine ⟨⟨c.size - 1, List.mem_range.mpr (by omega)⟩, List.mem_attach _ _, c, ?_, cs, ?_, rfl⟩
        · have e : c.size - 1 + 1 = c.size := by omega
          rw [e]
          by_cases hlt : c.size < m + 1
          · exact (ih c.size hlt).1 c rfl
          · have : c.size = m + 1 := by omega
            rw [this]; exact hT c this
        · exact (ih (m - (c.size - 1)) (by omega)).2 cs (by omega)

theorem mem_treesOfSize (t : Tree) : t ∈ treesOfSize t.size :=
  (mem_forests_treesOfSize t.size).1 t rfl

/-- Trees with at most `n` vertices. -/
def treesUpTo (n : Nat) : List Tree := (List.range (n + 1)).flatMap treesOfSize

theorem mem_treesUpTo {t : Tree} {n : Nat} (h : t.size ≤ n) : t ∈ treesUpTo n :=
  List.mem_flatMap.mpr ⟨t.size, List.mem_range.mpr (by omega), mem_treesOfSize t⟩
