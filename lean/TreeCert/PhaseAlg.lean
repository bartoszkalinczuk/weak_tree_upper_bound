/-!
# Phase algebra

A *phase* with offset `o` takes the size limit `Z` to `Z + (Z - o)` (truncated subtraction): playing
a ray of trees with sizes `o + 1, …, Z` adds `Z - o` moves. `run P Z` applies the phases of the list
`P` in order. Facts: every `run` is monotone in `Z` and never decreases `Z`; the ascending order is
the best order (`run_sort_ge`); more phases never hurt (`sortRun_append_ge`); and playing a list
`R` first is dominated by the sorted run of everything (`sortRun_front`).
-/

namespace Phase

def g (o Z : Nat) : Nat := Z + (Z - o)

def run : List Nat → Nat → Nat
  | [], Z => Z
  | o :: P, Z => run P (g o Z)

theorem g_mono (o : Nat) {Z Z' : Nat} (h : Z ≤ Z') : g o Z ≤ g o Z' := by unfold g; omega

theorem le_g (o Z : Nat) : Z ≤ g o Z := by unfold g; omega

theorem run_mono : ∀ (P : List Nat) {Z Z' : Nat}, Z ≤ Z' → run P Z ≤ run P Z'
  | [], _, _, h => h
  | o :: P, _, _, h => run_mono P (g_mono o h)

theorem le_run : ∀ (P : List Nat) (Z : Nat), Z ≤ run P Z
  | [], _ => Nat.le_refl _
  | o :: P, Z => Nat.le_trans (le_g o Z) (le_run P _)

theorem run_append (P Q : List Nat) (Z : Nat) : run (P ++ Q) Z = run Q (run P Z) := by
  induction P generalizing Z with
  | nil => rfl
  | cons o P ih => exact ih _

/-- Smaller offsets first is better (exchange of two adjacent phases). -/
theorem swap' {a b : Nat} (hab : a ≤ b) (Z : Nat) : g a (g b Z) ≤ g b (g a Z) := by
  unfold g; omega

def insert (o : Nat) : List Nat → List Nat
  | [] => [o]
  | a :: L => if o ≤ a then o :: a :: L else a :: insert o L

def sort : List Nat → List Nat
  | [] => []
  | o :: P => insert o (sort P)

theorem run_insert_ge (o : Nat) : ∀ (L : List Nat) (Z : Nat), run (o :: L) Z ≤ run (insert o L) Z
  | [], _ => Nat.le_refl _
  | a :: L, Z => by
    unfold insert
    split
    · exact Nat.le_refl _
    · rename_i h
      -- run (o :: a :: L) Z = run L (g a (g o Z)) ≤ run L (g o (g a Z)) = run (o :: L) (g a Z)
      show run L (g a (g o Z)) ≤ run (insert o L) (g a Z)
      exact Nat.le_trans (run_mono L (swap' (by omega) Z)) (run_insert_ge o L (g a Z))

theorem run_le_sort : ∀ (P : List Nat) (Z : Nat), run P Z ≤ run (sort P) Z
  | [], _ => Nat.le_refl _
  | o :: P, Z => Nat.le_trans (run_le_sort P (g o Z)) (run_insert_ge o (sort P) Z)

theorem perm_insert (o : Nat) : ∀ L : List Nat, (insert o L).Perm (o :: L)
  | [] => List.Perm.refl _
  | a :: L => by
    unfold insert
    split
    · exact List.Perm.refl _
    · exact ((perm_insert o L).cons a).trans (List.Perm.swap o a L)

theorem perm_sort : ∀ P : List Nat, (sort P).Perm P
  | [] => List.Perm.refl _
  | o :: P => (perm_insert o (sort P)).trans ((perm_sort P).cons o)

theorem sorted_insert (o : Nat) : ∀ L : List Nat, L.Pairwise (· ≤ ·) → (insert o L).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | a :: L, h => by
    unfold insert
    split
    · rename_i hoa
      refine List.Pairwise.cons ?_ h
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hoa
      · exact Nat.le_trans hoa (List.rel_of_pairwise_cons h hb)
    · rename_i hoa
      refine List.Pairwise.cons ?_ (sorted_insert o L h.tail)
      intro b hb
      have := (perm_insert o L).subset hb
      simp only [List.mem_cons] at this
      rcases this with rfl | hb'
      · omega
      · exact List.rel_of_pairwise_cons h hb'

theorem sorted_sort : ∀ P : List Nat, (sort P).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | o :: P => sorted_insert o _ (sorted_sort P)

theorem sort_eq_of_perm {P Q : List Nat} (h : P.Perm Q) : sort P = sort Q :=
  List.Perm.eq_of_pairwise (fun _a _b _ _ h1 h2 => Nat.le_antisymm h1 h2) (sorted_sort P) (sorted_sort Q)
    (((perm_sort P).trans h).trans (perm_sort Q).symm)

/-- The sorted run of a multiset. -/
def sortRun (P : List Nat) (Z : Nat) : Nat := run (sort P) Z

theorem run_le_sortRun_of_perm {P Q : List Nat} (h : P.Perm Q) (Z : Nat) : run P Z ≤ sortRun Q Z := by
  unfold sortRun; rw [← sort_eq_of_perm h]; exact run_le_sort P Z

theorem sortRun_mono (P : List Nat) {Z Z' : Nat} (h : Z ≤ Z') : sortRun P Z ≤ sortRun P Z' :=
  run_mono _ h

/-- Playing `R` first (in any order) and then the rest sorted is dominated by the sorted run of all. -/
theorem sortRun_front (R P : List Nat) (Z : Nat) : sortRun P (run R Z) ≤ sortRun (R ++ P) Z := by
  have : run (R ++ sort P) Z ≤ sortRun (R ++ P) Z :=
    run_le_sortRun_of_perm ((perm_sort P).append_left R) Z
  rw [run_append] at this
  exact this

/-- More phases never hurt. -/
theorem sortRun_append_ge (R P : List Nat) (Z : Nat) : sortRun P Z ≤ sortRun (R ++ P) Z :=
  Nat.le_trans (sortRun_mono P (le_run R Z)) (sortRun_front R P Z)

end Phase
