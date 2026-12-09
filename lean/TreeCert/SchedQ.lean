import TreeCert.Op15

/-!
# Schedule potential: plane 1 and a quadrant

`schedO` is the best final limit over all interleavings of the plane-1 rows (entered when first
used: `full`, or a fixed list of rows) with the rows and columns of an opened quadrant (each a chain,
top first). `schedU` adds an unopened quadrant: its open step (`+1`) chooses the first move.
Every step map is monotone, so both are monotone in the limit; playing the first steps of chains
first is one of the schedules (`*_prefix` lemmas).
-/

open Tree Phase MP

/-- Plane rows `L` (fixed) interleaved with quadrant rows `R` and columns `C`. -/
def schedR (L R C : List Nat) (Z : Nat) : Nat :=
  max Z (max
    (if h : L ≠ [] then schedR L.tail R C (g (L.head h) Z) else 0)
    (max (if h : R ≠ [] then schedR L R.tail C (g (R.head h) Z) else 0)
      (if h : C ≠ [] then schedR L R C.tail (g (C.head h) Z) else 0)))
termination_by L.length + R.length + C.length
decreasing_by
  all_goals simp only [List.length_tail]
  all_goals have := List.length_pos_iff.mpr h
  all_goals omega

/-- The full plane (entered at the current limit when first used) interleaved with `R`, `C`. -/
def schedF (R C : List Nat) (Z : Nat) : Nat :=
  max Z (max (schedR (triRows 1 Z) R C Z)
    (max (if h : R ≠ [] then schedF R.tail C (g (R.head h) Z) else 0)
      (if h : C ≠ [] then schedF R C.tail (g (C.head h) Z) else 0)))
termination_by R.length + C.length
decreasing_by
  all_goals simp only [List.length_tail]
  all_goals have := List.length_pos_iff.mpr h
  all_goals omega

inductive PSt where
  | full
  | rows (L : List Nat)

def schedO : PSt → List Nat → List Nat → Nat → Nat
  | .full, R, C, Z => schedF R C Z
  | .rows L, R, C, Z => schedR L R C Z

/-- First moves `(a, b)` of a quadrant with offset `o` legal at limit `Z`. -/
def openPairs (o Z : Nat) : List (Nat × Nat) :=
  (List.range Z).flatMap fun a => (List.range Z).filterMap fun b =>
    if 1 ≤ a ∧ 1 ≤ b ∧ a + b + o ≤ Z then some (a, b) else none

def qRows (o a b : Nat) : List Nat := chain (b - 1 + o + (a - 1)) 1 (b - 1)
def qCols (o a : Nat) : List Nat := chain (a - 1 + o) 1 (a - 1)

/-- With an unopened quadrant: plane rows `L` (or the full plane) and the open step. -/
def schedUR (o : Nat) (L : List Nat) (Z : Nat) : Nat :=
  max Z (max (if h : L ≠ [] then schedUR o L.tail (g (L.head h) Z) else 0)
    (maxList ((openPairs o Z).map fun ab => schedR L (qRows o ab.1 ab.2) (qCols o ab.1) (Z + 1))))
termination_by L.length
decreasing_by simp only [List.length_tail]; have := List.length_pos_iff.mpr h; omega

def schedUF (o : Nat) (Z : Nat) : Nat :=
  max Z (max (schedUR o (triRows 1 Z) Z)
    (maxList ((openPairs o Z).map fun ab => schedF (qRows o ab.1 ab.2) (qCols o ab.1) (Z + 1))))

def schedU (o : Nat) : PSt → Nat → Nat
  | .full, Z => schedUF o Z
  | .rows L, Z => schedUR o L Z

theorem max_le_max' {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : max a c ≤ max b d := by
  simp only [Nat.max_def]; split <;> split <;> omega

theorem le_schedR (L R C : List Nat) (Z : Nat) : Z ≤ schedR L R C Z := by
  rw [schedR]; exact Nat.le_max_left _ _

theorem schedR_L (x : Nat) (L R C : List Nat) (Z : Nat) : schedR L R C (g x Z) ≤ schedR (x :: L) R C Z := by
  conv => rhs; rw [schedR]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_left _ _)
  simp

theorem schedR_R (x : Nat) (L R C : List Nat) (Z : Nat) : schedR L R C (g x Z) ≤ schedR L (x :: R) C Z := by
  conv => rhs; rw [schedR]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_left _ _)
  simp

theorem schedR_C (x : Nat) (L R C : List Nat) (Z : Nat) : schedR L R C (g x Z) ≤ schedR L R (x :: C) Z := by
  conv => rhs; rw [schedR]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  simp

theorem schedR_prefL : ∀ (D L R C : List Nat) (Z : Nat), schedR L R C (run D Z) ≤ schedR (D ++ L) R C Z
  | [], _, _, _, _ => Nat.le_refl _
  | d :: D, L, R, C, Z => Nat.le_trans (schedR_prefL D L R C (g d Z)) (schedR_L d (D ++ L) R C Z)

theorem schedR_prefR (L : List Nat) : ∀ (D R C : List Nat) (Z : Nat), schedR L R C (run D Z) ≤ schedR L (D ++ R) C Z
  | [], _, _, _ => Nat.le_refl _
  | d :: D, R, C, Z => Nat.le_trans (schedR_prefR L D R C (g d Z)) (schedR_R d L (D ++ R) C Z)

theorem schedR_prefC (L R : List Nat) : ∀ (D C : List Nat) (Z : Nat), schedR L R C (run D Z) ≤ schedR L R (D ++ C) Z
  | [], _, _ => Nat.le_refl _
  | d :: D, C, Z => Nat.le_trans (schedR_prefC L R D C (g d Z)) (schedR_C d L R (D ++ C) Z)

theorem schedR_mono : ∀ (n : Nat) (L R C : List Nat), L.length + R.length + C.length = n → ∀ {Z Z' : Nat}, Z ≤ Z' →
    schedR L R C Z ≤ schedR L R C Z' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro L R C hn Z Z' h
    rw [schedR, schedR]
    refine max_le_max' h (max_le_max' ?_ (max_le_max' ?_ ?_))
    · split
      · rename_i hL
        have := List.length_pos_iff.mpr hL
        exact ih _ (by rw [← hn]; simp only [List.length_tail]; omega) _ _ _ rfl (g_mono _ h)
      · exact Nat.le_refl _
    · split
      · rename_i hR
        have := List.length_pos_iff.mpr hR
        exact ih _ (by rw [← hn]; simp only [List.length_tail]; omega) _ _ _ rfl (g_mono _ h)
      · exact Nat.le_refl _
    · split
      · rename_i hC
        have := List.length_pos_iff.mpr hC
        exact ih _ (by rw [← hn]; simp only [List.length_tail]; omega) _ _ _ rfl (g_mono _ h)
      · exact Nat.le_refl _

theorem schedR_mono' (L R C : List Nat) {Z Z' : Nat} (h : Z ≤ Z') : schedR L R C Z ≤ schedR L R C Z' :=
  schedR_mono _ L R C rfl h

theorem schedR_tri {Z Z' : Nat} (R C : List Nat) (h : Z ≤ Z') :
    schedR (triRows 1 Z) R C Z ≤ schedR (triRows 1 Z') R C Z' := by
  obtain ⟨D, hD⟩ := triRows_grows 1 Z' Z h
  rw [hD]
  exact Nat.le_trans (schedR_mono' _ _ _ (Nat.le_trans h (le_run D Z'))) (schedR_prefL D _ R C Z')

theorem le_schedF (R C : List Nat) (Z : Nat) : Z ≤ schedF R C Z := by
  rw [schedF]; exact Nat.le_max_left _ _

theorem schedF_enter (R C : List Nat) (Z : Nat) : schedR (triRows 1 Z) R C Z ≤ schedF R C Z := by
  conv => rhs; rw [schedF]
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem schedF_R (x : Nat) (R C : List Nat) (Z : Nat) : schedF R C (g x Z) ≤ schedF (x :: R) C Z := by
  conv => rhs; rw [schedF]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_left _ _)
  simp

theorem schedF_C (x : Nat) (R C : List Nat) (Z : Nat) : schedF R C (g x Z) ≤ schedF R (x :: C) Z := by
  conv => rhs; rw [schedF]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  simp

theorem schedF_prefR : ∀ (D R C : List Nat) (Z : Nat), schedF R C (run D Z) ≤ schedF (D ++ R) C Z
  | [], _, _, _ => Nat.le_refl _
  | d :: D, R, C, Z => Nat.le_trans (schedF_prefR D R C (g d Z)) (schedF_R d (D ++ R) C Z)

theorem schedF_prefC (R : List Nat) : ∀ (D C : List Nat) (Z : Nat), schedF R C (run D Z) ≤ schedF R (D ++ C) Z
  | [], _, _ => Nat.le_refl _
  | d :: D, C, Z => Nat.le_trans (schedF_prefC R D C (g d Z)) (schedF_C d R (D ++ C) Z)

theorem schedF_mono : ∀ (n : Nat) (R C : List Nat), R.length + C.length = n → ∀ {Z Z' : Nat}, Z ≤ Z' →
    schedF R C Z ≤ schedF R C Z' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro R C hn Z Z' h
    rw [schedF, schedF]
    refine max_le_max' h (max_le_max' (schedR_tri R C h) (max_le_max' ?_ ?_))
    · split
      · rename_i hR
        have := List.length_pos_iff.mpr hR
        exact ih _ (by rw [← hn]; simp only [List.length_tail]; omega) _ _ rfl (g_mono _ h)
      · exact Nat.le_refl _
    · split
      · rename_i hC
        have := List.length_pos_iff.mpr hC
        exact ih _ (by rw [← hn]; simp only [List.length_tail]; omega) _ _ rfl (g_mono _ h)
      · exact Nat.le_refl _

theorem schedF_mono' (R C : List Nat) {Z Z' : Nat} (h : Z ≤ Z') : schedF R C Z ≤ schedF R C Z' :=
  schedF_mono _ R C rfl h

theorem schedR_le_F (R C : List Nat) (Z : Nat) : schedR (triRows 1 Z) R C Z ≤ schedF R C Z := schedF_enter R C Z

theorem mem_openPairs {o Z a b : Nat} : (a, b) ∈ openPairs o Z ↔ 1 ≤ a ∧ 1 ≤ b ∧ a + b + o ≤ Z := by
  unfold openPairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', -, b', -, h, rfl, rfl⟩; exact h
  · intro h; exact ⟨a, by omega, b, by omega, h, rfl, rfl⟩

theorem maxList_mono {α : Type} {l l' : List α} {f f' : α → Nat} (hs : ∀ x ∈ l, x ∈ l') (hf : ∀ x, f x ≤ f' x) :
    maxList (l.map f) ≤ maxList (l'.map f') :=
  maxList_le fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact Nat.le_trans (hf x) (le_maxList (List.mem_map.mpr ⟨x, hs x hx, rfl⟩))

theorem openPairs_mono {o Z Z' : Nat} (h : Z ≤ Z') : ∀ x ∈ openPairs o Z, x ∈ openPairs o Z' := by
  intro ⟨a, b⟩ hx
  rw [mem_openPairs] at hx ⊢; omega

theorem le_schedUR (o : Nat) (L : List Nat) (Z : Nat) : Z ≤ schedUR o L Z := by
  rw [schedUR]; exact Nat.le_max_left _ _

theorem schedUR_L (o x : Nat) (L : List Nat) (Z : Nat) : schedUR o L (g x Z) ≤ schedUR o (x :: L) Z := by
  conv => rhs; rw [schedUR]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_left _ _)
  simp

theorem schedUR_open (o : Nat) (L : List Nat) (Z a b : Nat) (h : (a, b) ∈ openPairs o Z) :
    schedR L (qRows o a b) (qCols o a) (Z + 1) ≤ schedUR o L Z := by
  conv => rhs; rw [schedUR]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  exact le_maxList (List.mem_map.mpr ⟨(a, b), h, rfl⟩)

theorem schedUR_prefL (o : Nat) : ∀ (D L : List Nat) (Z : Nat), schedUR o L (run D Z) ≤ schedUR o (D ++ L) Z
  | [], _, _ => Nat.le_refl _
  | d :: D, L, Z => Nat.le_trans (schedUR_prefL o D L (g d Z)) (schedUR_L o d (D ++ L) Z)

theorem schedUR_mono (o : Nat) : ∀ (L : List Nat) {Z Z' : Nat}, Z ≤ Z' → schedUR o L Z ≤ schedUR o L Z'
  | L, Z, Z', h => by
    rw [schedUR, schedUR]
    refine max_le_max' h (max_le_max' ?_ ?_)
    · split
      · rename_i hL
        have := List.length_pos_iff.mpr hL
        exact schedUR_mono o L.tail (g_mono _ h)
      · exact Nat.le_refl _
    · exact maxList_mono (openPairs_mono h) fun _ => schedR_mono' _ _ _ (by omega)
termination_by L => L.length
decreasing_by simp only [List.length_tail]; omega

theorem le_schedUF (o Z : Nat) : Z ≤ schedUF o Z := by rw [schedUF]; exact Nat.le_max_left _ _

theorem schedUF_enter (o Z : Nat) : schedUR o (triRows 1 Z) Z ≤ schedUF o Z := by
  conv => rhs; rw [schedUF]
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem schedUF_open (o Z a b : Nat) (h : (a, b) ∈ openPairs o Z) :
    schedF (qRows o a b) (qCols o a) (Z + 1) ≤ schedUF o Z := by
  conv => rhs; rw [schedUF]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  exact le_maxList (List.mem_map.mpr ⟨(a, b), h, rfl⟩)

theorem schedUF_mono (o : Nat) {Z Z' : Nat} (h : Z ≤ Z') : schedUF o Z ≤ schedUF o Z' := by
  rw [schedUF, schedUF]
  refine max_le_max' h (max_le_max' ?_ ?_)
  · obtain ⟨D, hD⟩ := triRows_grows 1 Z' Z h
    rw [hD]
    exact Nat.le_trans (schedUR_mono o _ (Nat.le_trans h (le_run D Z'))) (schedUR_prefL o D _ Z')
  · exact maxList_mono (openPairs_mono h) fun _ => schedF_mono' _ _ (by omega)
