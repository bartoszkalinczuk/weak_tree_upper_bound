import TreeCert.Enum
import TreeCert.Game

/-!
# The opening reduction

Every bad sequence (n = 3) of length >= 3 starts with three trees that are dominated by one of the
97 openings below: each tree of the listed opening is above one of the actual first three trees,
so (by transitivity) every tree still allowed after the actual opening is allowed after the listed
one. The finite check runs over all trees with at most 4, 5, 6 vertices (`treesUpTo`, complete by
`mem_treesUpTo`) with the decision procedure `decEmb` (`decEmb_iff`).
-/

open Tree

private abbrev L : Tree := node []

/-- The 97 non-dominated three-tree openings (generated from `treesearch.hybrid.openings(3, 3)`). -/
def openings97 : List (List Tree) := [
  [node [L, L, L], node [node [L], node [L]], node [node [node [L], L], L]],
  [node [L, L, L], node [node [L], node [L]], node [node [node [L, L]], L]],
  [node [L, L, L], node [node [L], node [L]], node [node [node [node [L]]], L]],
  [node [L, L, L], node [node [L], node [L]], node [node [node [L, L], L]]],
  [node [L, L, L], node [node [L], node [L]], node [node [node [node [L]], L]]],
  [node [L, L, L], node [node [L], node [L]], node [node [node [node [L], L]]]],
  [node [L, L, L], node [node [L], node [L]], node [node [node [node [L, L]]]]],
  [node [L, L, L], node [node [L], node [L]], node [node [node [node [node [L]]]]]],
  [node [L, L, L], node [node [L, L], L], node [node [node [node [L]]], L]],
  [node [L, L, L], node [node [L, L], L], node [node [node [L]], node [L]]],
  [node [L, L, L], node [node [L, L], L], node [node [node [node [L]], L]]],
  [node [L, L, L], node [node [L, L], L], node [node [node [L], node [L]]]],
  [node [L, L, L], node [node [L, L], L], node [node [node [node [L], L]]]],
  [node [L, L, L], node [node [L, L], L], node [node [node [node [L, L]]]]],
  [node [L, L, L], node [node [L, L], L], node [node [node [node [node [L]]]]]],
  [node [L, L, L], node [node [node [L, L]]], node [node [node [L], L], L]],
  [node [L, L, L], node [node [node [L, L]]], node [node [node [node [L]]], L]],
  [node [L, L, L], node [node [node [L, L]]], node [node [L, L], node [L]]],
  [node [L, L, L], node [node [node [L, L]]], node [node [node [L]], node [L]]],
  [node [L, L, L], node [node [node [L, L]]], node [node [node [node [L]], L]]],
  [node [L, L, L], node [node [node [L, L]]], node [node [node [L], node [L]]]],
  [node [L, L, L], node [node [node [L, L]]], node [node [node [node [node [L]]]]]],
  [node [L, L, L], node [node [node [L]], L], node [node [L, L], node [L]]],
  [node [L, L, L], node [node [node [L]], L], node [node [node [L, L], L]]],
  [node [L, L, L], node [node [node [L]], L], node [node [node [L], node [L]]]],
  [node [L, L, L], node [node [node [L]], L], node [node [node [node [L], L]]]],
  [node [L, L, L], node [node [node [L]], L], node [node [node [node [L, L]]]]],
  [node [L, L, L], node [node [node [L]], L], node [node [node [node [node [L]]]]]],
  [node [L, L, L], node [node [node [L], L]], node [node [node [L, L]], L]],
  [node [L, L, L], node [node [node [L], L]], node [node [node [node [L]]], L]],
  [node [L, L, L], node [node [node [L], L]], node [node [L, L], node [L]]],
  [node [L, L, L], node [node [node [L], L]], node [node [node [L]], node [L]]],
  [node [L, L, L], node [node [node [L], L]], node [node [node [node [L, L]]]]],
  [node [L, L, L], node [node [node [L], L]], node [node [node [node [node [L]]]]]],
  [node [L, L, L], node [node [node [node [L]]]], node [node [node [L], L], L]],
  [node [L, L, L], node [node [node [node [L]]]], node [node [node [L, L]], L]],
  [node [L, L, L], node [node [node [node [L]]]], node [node [L, L], node [L]]],
  [node [L, L, L], node [node [node [node [L]]]], node [node [node [L]], node [L]]],
  [node [L, L, L], node [node [node [node [L]]]], node [node [node [L, L], L]]],
  [node [L, L, L], node [node [node [node [L]]]], node [node [node [L], node [L]]]],
  [node [node [L, L]], node [L, L, L, L], node [node [node [L]], L, L]],
  [node [node [L, L]], node [L, L, L, L], node [node [L], node [L], L]],
  [node [node [L, L]], node [L, L, L, L], node [node [node [node [L]]], L]],
  [node [node [L, L]], node [L, L, L, L], node [node [node [L]], node [L]]],
  [node [node [L, L]], node [L, L, L, L], node [node [node [node [node [L]]]]]],
  [node [node [L, L]], node [node [L], node [L]], node [L, L, L, L, L]],
  [node [node [L, L]], node [node [L], node [L]], node [node [L], L, L, L]],
  [node [node [L, L]], node [node [L], node [L]], node [node [node [L]], L, L]],
  [node [node [L, L]], node [node [L], node [L]], node [node [node [node [L]]], L]],
  [node [node [L, L]], node [node [L], node [L]], node [node [node [node [node [L]]]]]],
  [node [node [L, L]], node [node [node [node [L]]]], node [L, L, L, L, L]],
  [node [node [L, L]], node [node [node [node [L]]]], node [node [L], L, L, L]],
  [node [node [L, L]], node [node [node [node [L]]]], node [node [node [L]], L, L]],
  [node [node [L, L]], node [node [node [node [L]]]], node [node [L], node [L], L]],
  [node [node [L, L]], node [node [node [node [L]]]], node [node [node [L]], node [L]]],
  [node [node [node [L]]], node [node [L], node [L]], node [L, L, L, L, L]],
  [node [node [node [L]]], node [node [L], node [L]], node [node [L], L, L, L]],
  [node [node [node [L]]], node [node [L], node [L]], node [node [L, L], L, L]],
  [node [node [node [L]]], node [node [L], node [L]], node [node [L, L, L], L]],
  [node [node [node [L]]], node [node [L], node [L]], node [node [L, L, L, L]]],
  [node [node [node [L]]], node [node [L, L, L]], node [L, L, L, L, L]],
  [node [node [node [L]]], node [node [L, L, L]], node [node [L], L, L, L]],
  [node [node [node [L]]], node [node [L, L, L]], node [node [L, L], L, L]],
  [node [node [node [L]]], node [node [L, L, L]], node [node [L], node [L], L]],
  [node [node [node [L]]], node [node [L, L, L]], node [node [L, L], node [L]]],
  [node [node [L, L]], node [node [L], L, L], node [L, L, L, L, L]],
  [node [node [L, L]], node [node [L], L, L], node [node [node [node [L]]], L]],
  [node [node [L, L]], node [node [L], L, L], node [node [node [L]], node [L]]],
  [node [node [L, L]], node [node [L], L, L], node [node [node [node [node [L]]]]]],
  [node [node [L, L]], node [node [node [L]], L], node [L, L, L, L, L]],
  [node [node [L, L]], node [node [node [L]], L], node [node [L], L, L, L]],
  [node [node [L, L]], node [node [node [L]], L], node [node [L], node [L], L]],
  [node [node [L, L]], node [node [node [L]], L], node [node [node [node [node [L]]]]]],
  [node [node [node [L]]], node [L, L, L, L], node [node [L, L], L, L]],
  [node [node [node [L]]], node [L, L, L, L], node [node [L], node [L], L]],
  [node [node [node [L]]], node [L, L, L, L], node [node [L, L, L], L]],
  [node [node [node [L]]], node [L, L, L, L], node [node [L, L], node [L]]],
  [node [node [node [L]]], node [node [L], L, L], node [L, L, L, L, L]],
  [node [node [node [L]]], node [node [L], L, L], node [node [L, L, L], L]],
  [node [node [node [L]]], node [node [L], L, L], node [node [L, L], node [L]]],
  [node [node [node [L]]], node [node [L], L, L], node [node [L, L, L, L]]],
  [node [node [node [L]]], node [node [L, L], L], node [L, L, L, L, L]],
  [node [node [node [L]]], node [node [L, L], L], node [node [L], L, L, L]],
  [node [node [node [L]]], node [node [L, L], L], node [node [L], node [L], L]],
  [node [node [node [L]]], node [node [L, L], L], node [node [L, L, L, L]]],
  [node [node [L], L], node [L, L, L, L], node [node [node [L, L, L]]]],
  [node [node [L], L], node [L, L, L, L], node [node [node [node [L, L]]]]],
  [node [node [L], L], node [L, L, L, L], node [node [node [node [node [L]]]]]],
  [node [node [L], L], node [node [L, L, L]], node [L, L, L, L, L]],
  [node [node [L], L], node [node [L, L, L]], node [node [node [node [L, L]]]]],
  [node [node [L], L], node [node [L, L, L]], node [node [node [node [node [L]]]]]],
  [node [node [L], L], node [node [node [L, L]]], node [L, L, L, L, L]],
  [node [node [L], L], node [node [node [L, L]]], node [node [L, L, L, L]]],
  [node [node [L], L], node [node [node [L, L]]], node [node [node [node [node [L]]]]]],
  [node [node [L], L], node [node [node [node [L]]]], node [L, L, L, L, L]],
  [node [node [L], L], node [node [node [node [L]]]], node [node [L, L, L, L]]],
  [node [node [L], L], node [node [node [node [L]]]], node [node [node [L, L, L]]]]]

/-- `o` dominates the actual opening `a`: every tree of `o` is above some tree of `a`. -/
def dominatedBy (a o : List Tree) : Bool := o.all fun x => a.any fun y => decEmb y x

def openingCheck : Bool :=
  (treesUpTo 4).all fun t1 => (treesUpTo 5).all fun t2 => (treesUpTo 6).all fun t3 =>
    !(t2.size ≤ 5 && t3.size ≤ 6 && !decEmb t1 t2 && !decEmb t1 t3 && !decEmb t2 t3) ||
    openings97.any fun o => dominatedBy [t1, t2, t3] o

theorem openingCheck_true : openingCheck = true := by native_decide

theorem opening_reduction (seq : List Tree) (h : Bad 3 seq) (h3 : 3 ≤ seq.length) :
    ∃ o ∈ openings97, ∀ x ∈ o, ∃ y ∈ seq.take 3, Emb y x := by
  have s0 := h.1 0 (by omega); have s1 := h.1 1 (by omega); have s2 := h.1 2 (by omega)
  have e01 := h.2 0 1 (by omega) (by omega)
  have e02 := h.2 0 2 (by omega) (by omega)
  have e12 := h.2 1 2 (by omega) (by omega)
  have hc := openingCheck_true
  unfold openingCheck at hc
  simp only [List.all_eq_true] at hc
  have := hc seq[0] (mem_treesUpTo (by omega)) seq[1] (mem_treesUpTo (by omega))
    seq[2] (mem_treesUpTo (by omega))
  have d01 : decEmb seq[0] seq[1] = false := by
    cases e : decEmb seq[0] seq[1]
    · rfl
    · exact absurd ((decEmb_iff _ _).mp e) e01
  have d02 : decEmb seq[0] seq[2] = false := by
    cases e : decEmb seq[0] seq[2]
    · rfl
    · exact absurd ((decEmb_iff _ _).mp e) e02
  have d12 : decEmb seq[1] seq[2] = false := by
    cases e : decEmb seq[1] seq[2]
    · rfl
    · exact absurd ((decEmb_iff _ _).mp e) e12
  have hs1 : seq[1].size ≤ 5 := by omega
  have hs2 : seq[2].size ≤ 6 := by omega
  simp only [hs1, hs2, d01, d02, d12, decide_true, Bool.true_and, Bool.not_false, Bool.and_true,
    Bool.not_true, Bool.false_or, List.any_eq_true] at this
  obtain ⟨o, ho, hd⟩ := this
  refine ⟨o, ho, fun x hx => ?_⟩
  unfold dominatedBy at hd
  simp only [List.all_eq_true, List.any_eq_true] at hd
  obtain ⟨y, hy, hyx⟩ := hd x hx
  have htake : seq.take 3 = [seq[0], seq[1], seq[2]] := by
    match seq, h3 with
    | a :: b :: c :: rest, _ => rfl
  exact ⟨y, htake ▸ hy, (decEmb_iff _ _).mp hyx⟩
