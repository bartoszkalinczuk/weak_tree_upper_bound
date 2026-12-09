import TreeCert.Chain

/-!
# The family game: the potential and its comparison lemma

Fixed families (rays, triangle strips) contribute a fixed list of phases (`base`); *growing*
families (full triangles, later full quadrants) contribute phases depending on the limit `Z` at which
they are entered, monotonically: entered later, they have extra phases in front
(`Grows ph : Z' ≤ Z → ∃ D, ph Z = D ++ ph Z'`). `value base fams order N` enters the growing
families in `order`, each at the limit given by sorting everything collected so far, and returns
the sorted run of all phases.

`value_ge`: if the phases before a move are `E ++` (the phases after it), and playing `E` first from
`N` reaches `N'`, then the value before (from `N`) is at least the value after (from `N'`).
-/

namespace Phase

theorem chain_append (d : Nat) : ∀ (k m A : Nat), chain A d (k + m) = chain A d k ++ chain (A - k * d) d m
  | 0, m, A => by simp [chain]
  | k + 1, m, A => by
    rw [Nat.add_right_comm, chain, chain, chain_append d k m (A - d)]
    simp only [List.cons_append]
    have e : A - d - k * d = A - (k + 1) * d := by rw [Nat.succ_mul, Nat.sub_sub, Nat.add_comm d]
    rw [e]

def Grows (ph : Nat → List Nat) : Prop := ∀ Z Z', Z' ≤ Z → ∃ D, ph Z = D ++ ph Z'

/-- Rows of a full triangle with offset `o` entered at `Z`. -/
def triRows (o Z : Nat) : List Nat := chain (o + 2 * ((Z - o) / 2) - 1) 2 ((Z - o) / 2)

theorem triRows_grows (o : Nat) : Grows (triRows o) := by
  intro Z Z' h
  have hH : (Z' - o) / 2 ≤ (Z - o) / 2 := Nat.div_le_div_right (by omega)
  refine ⟨chain (o + 2 * ((Z - o) / 2) - 1) 2 ((Z - o) / 2 - (Z' - o) / 2), ?_⟩
  unfold triRows
  generalize (Z - o) / 2 = H at hH ⊢
  generalize (Z' - o) / 2 = H' at hH ⊢
  have := chain_append 2 (H - H') H' (o + 2 * H - 1)
  have e1 : H - H' + H' = H := by omega
  have e2 : o + 2 * H - 1 - (H - H') * 2 = o + 2 * H' - 1 := by
    rw [Nat.sub_mul]; omega
  rw [e1, e2] at this
  exact this

def collect (start : Nat) : List (Nat → List Nat) → List Nat → List Nat
  | [], acc => acc
  | ph :: rest, acc => collect start rest (acc ++ ph (sortRun acc start))

def value (base : List Nat) (fams : List (Nat → List Nat)) (N : Nat) : Nat :=
  sortRun (collect N fams base) N

/-- The comparison invariant. -/
theorem collect_ge (N N' : Nat) : ∀ (fams : List (Nat → List Nat)), (∀ ph ∈ fams, Grows ph) →
    ∀ (acc acc' E : List Nat), acc.Perm (E ++ acc') → N' ≤ run E N →
    ∃ E', (collect N fams acc).Perm (E' ++ collect N' fams acc') ∧ N' ≤ run E' N
  | [], _, acc, acc', E, hp, hE => ⟨E, hp, hE⟩
  | ph :: rest, hg, acc, acc', E, hp, hE => by
    -- entry limits: sortRun acc N ≥ sortRun acc' N'
    have hZ : sortRun acc' N' ≤ sortRun acc N := by
      have h1 : sortRun acc N = sortRun (E ++ acc') N := by
        unfold sortRun; rw [sort_eq_of_perm hp]
      rw [h1]
      exact Nat.le_trans (sortRun_mono acc' hE) (sortRun_front E acc' N)
    obtain ⟨D, hD⟩ := hg ph (List.mem_cons_self) _ _ hZ
    refine collect_ge N N' rest (fun q hq => hg q (List.mem_cons_of_mem _ hq))
      (acc ++ ph (sortRun acc N)) (acc' ++ ph (sortRun acc' N')) (E ++ D) ?_ ?_
    · rw [hD]
      have := hp.append (List.Perm.refl (D ++ ph (sortRun acc' N')))
      refine this.trans ?_
      simp only [List.append_assoc]
      refine List.Perm.append_left E ?_
      have h2 := (List.perm_append_comm (l₁ := acc') (l₂ := D)).append_right (ph (sortRun acc' N'))
      simpa only [List.append_assoc] using h2
    · rw [run_append]
      exact Nat.le_trans hE (le_run D _)

theorem value_ge {base base' E : List Nat} {fams : List (Nat → List Nat)} (hg : ∀ ph ∈ fams, Grows ph)
    {N N' : Nat} (hp : base.Perm (E ++ base')) (hE : N' ≤ run E N) :
    value base' fams N' ≤ value base fams N := by
  obtain ⟨E', hp', hE'⟩ := collect_ge N N' fams hg base base' E hp hE
  unfold value
  have h1 : sortRun (collect N fams base) N = sortRun (E' ++ collect N' fams base') N := by
    unfold sortRun; rw [sort_eq_of_perm hp']
  rw [h1]
  exact Nat.le_trans (sortRun_mono _ hE') (sortRun_front E' _ N)

end Phase

namespace Phase

def maxList : List Nat → Nat
  | [] => 0
  | a :: l => max a (maxList l)

theorem le_maxList : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ maxList l
  | x :: xs, a, h => by
    simp only [maxList]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxList h) (Nat.le_max_right _ _)

theorem maxList_le : ∀ {l : List Nat} {c : Nat}, (∀ a ∈ l, a ≤ c) → maxList l ≤ c
  | [], _, _ => Nat.zero_le _
  | x :: xs, c, h => Nat.max_le.mpr ⟨h x (by simp), maxList_le fun a ha => h a (by simp [ha])⟩

/-- The potential's core: the best entry order of the growing families. -/
def bestVal (acc : List Nat) : List (Nat → List Nat) → Nat → Nat
  | [], N => sortRun acc N
  | g :: gs, N =>
    maxList ((List.finRange (gs.length + 1)).map fun (i : Fin (gs.length + 1)) =>
      bestVal (acc ++ ((g :: gs).get ⟨i.val, by simp⟩) (sortRun acc N)) ((g :: gs).eraseIdx i.val) N)
termination_by gs => gs.length
decreasing_by simp [List.length_eraseIdx, i.isLt]

theorem bestVal_cons (acc : List Nat) (g : Nat → List Nat) (gs : List (Nat → List Nat)) (N : Nat) :
    bestVal acc (g :: gs) N = maxList ((List.finRange (gs.length + 1)).map fun (i : Fin (gs.length + 1)) =>
      bestVal (acc ++ ((g :: gs).get ⟨i.val, by simp⟩) (sortRun acc N)) ((g :: gs).eraseIdx i.val) N) := by
  rw [bestVal]

/-- Choosing any growing family first is dominated by the best order. -/
theorem bestVal_choose (acc : List Nat) (gs : List (Nat → List Nat)) (N : Nat) (i : Nat)
    (hi : i < gs.length) :
    bestVal (acc ++ gs[i] (sortRun acc N)) (gs.eraseIdx i) N ≤ bestVal acc gs N := by
  cases gs with
  | nil => cases hi
  | cons g gs =>
    rw [bestVal_cons]
    exact le_maxList (List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, by simp [List.get_eq_getElem]⟩)

theorem bestVal_ge (N N' : Nat) : ∀ (gs : List (Nat → List Nat)), (∀ ph ∈ gs, Grows ph) →
    ∀ (acc acc' E : List Nat), acc.Perm (E ++ acc') → N' ≤ run E N →
    bestVal acc' gs N' ≤ bestVal acc gs N
  | [], _, acc, acc', E, hp, hE => by
    simp only [bestVal]
    have h1 : sortRun acc N = sortRun (E ++ acc') N := by unfold sortRun; rw [sort_eq_of_perm hp]
    rw [h1]
    exact Nat.le_trans (sortRun_mono acc' hE) (sortRun_front E acc' N)
  | g :: gs, hg, acc, acc', E, hp, hE => by
    have hZ : sortRun acc' N' ≤ sortRun acc N := by
      have h1 : sortRun acc N = sortRun (E ++ acc') N := by unfold sortRun; rw [sort_eq_of_perm hp]
      rw [h1]
      exact Nat.le_trans (sortRun_mono acc' hE) (sortRun_front E acc' N)
    rw [bestVal_cons acc' g gs N']
    refine maxList_le fun a ha => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    simp only [List.get_eq_getElem]
    refine Nat.le_trans ?_ (bestVal_choose acc (g :: gs) N i.val (by simp))
    have hgi : Grows (g :: gs)[i.val] := hg _ (List.getElem_mem _)
    obtain ⟨D, hD⟩ := hgi _ _ hZ
    refine bestVal_ge N N' ((g :: gs).eraseIdx i.val) (fun q hq => hg q (List.mem_of_mem_eraseIdx hq))
      _ _ (E ++ D) ?_ ?_
    · rw [hD]
      have := hp.append (List.Perm.refl (D ++ (g :: gs)[i.val] (sortRun acc' N')))
      refine this.trans ?_
      simp only [List.append_assoc]
      refine List.Perm.append_left E ?_
      have h2 := (List.perm_append_comm (l₁ := acc') (l₂ := D)).append_right
        ((g :: gs)[i.val] (sortRun acc' N'))
      simpa only [List.append_assoc] using h2
    · rw [run_append]; exact Nat.le_trans hE (le_run D _)
termination_by gs => gs.length
decreasing_by all_goals (simp_wf; simp [List.length_eraseIdx, i.isLt])

theorem le_bestVal (acc : List Nat) : ∀ (gs : List (Nat → List Nat)) (N : Nat), N ≤ bestVal acc gs N
  | [], N => by simp only [bestVal]; exact le_run _ _
  | g :: gs, N => by
    have := bestVal_choose acc (g :: gs) N 0 (by simp)
    exact Nat.le_trans (le_bestVal _ _ N) this
termination_by gs => gs.length
decreasing_by simp [List.length_eraseIdx]

end Phase
