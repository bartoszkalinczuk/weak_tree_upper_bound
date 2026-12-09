import TreeCert.Op20Model

/-! # Best interleaving of four chains -/

open Phase

def sched4 (A B C D : List Nat) (Z : Nat) : Nat :=
  max Z (max (if h : A ≠ [] then sched4 A.tail B C D (g (A.head h) Z) else 0)
    (max (if h : B ≠ [] then sched4 A B.tail C D (g (B.head h) Z) else 0)
      (max (if h : C ≠ [] then sched4 A B C.tail D (g (C.head h) Z) else 0)
        (if h : D ≠ [] then sched4 A B C D.tail (g (D.head h) Z) else 0))))
termination_by A.length + B.length + C.length + D.length
decreasing_by
  all_goals simp only [List.length_tail]
  all_goals have := List.length_pos_iff.mpr h
  all_goals omega

theorem le_sched4 (A B C D : List Nat) (Z : Nat) : Z ≤ sched4 A B C D Z := by
  rw [sched4]; exact Nat.le_max_left _ _

theorem sched4_A (x : Nat) (A B C D : List Nat) (Z : Nat) : sched4 A B C D (g x Z) ≤ sched4 (x :: A) B C D Z := by
  conv => rhs; rw [sched4]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_left _ _)
  simp

theorem sched4_B (x : Nat) (A B C D : List Nat) (Z : Nat) : sched4 A B C D (g x Z) ≤ sched4 A (x :: B) C D Z := by
  conv => rhs; rw [sched4]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_left _ _)
  simp

theorem sched4_C (x : Nat) (A B C D : List Nat) (Z : Nat) : sched4 A B C D (g x Z) ≤ sched4 A B (x :: C) D Z := by
  conv => rhs; rw [sched4]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_left _ _)
  simp

theorem sched4_D (x : Nat) (A B C D : List Nat) (Z : Nat) : sched4 A B C D (g x Z) ≤ sched4 A B C (x :: D) Z := by
  conv => rhs; rw [sched4]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  simp

theorem sched4_pA (B C D : List Nat) : ∀ (P A : List Nat) (Z : Nat), sched4 A B C D (run P Z) ≤ sched4 (P ++ A) B C D Z
  | [], _, _ => Nat.le_refl _
  | d :: P, A, Z => Nat.le_trans (sched4_pA B C D P A (g d Z)) (sched4_A d (P ++ A) B C D Z)

theorem sched4_pB (A C D : List Nat) : ∀ (P B : List Nat) (Z : Nat), sched4 A B C D (run P Z) ≤ sched4 A (P ++ B) C D Z
  | [], _, _ => Nat.le_refl _
  | d :: P, B, Z => Nat.le_trans (sched4_pB A C D P B (g d Z)) (sched4_B d A (P ++ B) C D Z)

theorem sched4_pC (A B D : List Nat) : ∀ (P C : List Nat) (Z : Nat), sched4 A B C D (run P Z) ≤ sched4 A B (P ++ C) D Z
  | [], _, _ => Nat.le_refl _
  | d :: P, C, Z => Nat.le_trans (sched4_pC A B D P C (g d Z)) (sched4_C d A B (P ++ C) D Z)

theorem sched4_pD (A B C : List Nat) : ∀ (P D : List Nat) (Z : Nat), sched4 A B C D (run P Z) ≤ sched4 A B C (P ++ D) Z
  | [], _, _ => Nat.le_refl _
  | d :: P, D, Z => Nat.le_trans (sched4_pD A B C P D (g d Z)) (sched4_D d A B C (P ++ D) Z)

/-- Removing prefixes of all four chains, played one chain after another. -/
theorem sched4_pref (PA A PB B PC C PD D : List Nat) (Z : Nat) :
    sched4 A B C D (run (PA ++ PB ++ PC ++ PD) Z) ≤ sched4 (PA ++ A) (PB ++ B) (PC ++ C) (PD ++ D) Z := by
  rw [run_append, run_append, run_append]
  refine Nat.le_trans (sched4_pD A B C PD D _) ?_
  refine Nat.le_trans (sched4_pC A B (PD ++ D) PC C _) ?_
  refine Nat.le_trans (sched4_pB A (PC ++ C) (PD ++ D) PB B _) ?_
  exact sched4_pA (PB ++ B) (PC ++ C) (PD ++ D) PA A Z

theorem sched4_mono : ∀ (n : Nat) (A B C D : List Nat), A.length + B.length + C.length + D.length = n →
    ∀ {Z Z' : Nat}, Z ≤ Z' → sched4 A B C D Z ≤ sched4 A B C D Z' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro A B C D hn Z Z' h
    rw [sched4, sched4]
    refine max_le_max' h (max_le_max' ?_ (max_le_max' ?_ (max_le_max' ?_ ?_)))
    all_goals split
    all_goals first
      | exact Nat.le_refl _
      | (rename_i hL; have := List.length_pos_iff.mpr hL
         exact ih _ (by rw [← hn]; simp only [List.length_tail]; omega) _ _ _ _ rfl (g_mono _ h))

theorem sched4_mono' (A B C D : List Nat) {Z Z' : Nat} (h : Z ≤ Z') : sched4 A B C D Z ≤ sched4 A B C D Z' :=
  sched4_mono _ A B C D rfl h

theorem sortRun_perm {P Q : List Nat} (h : P.Perm Q) (Z : Nat) : sortRun P Z = sortRun Q Z := by
  unfold sortRun; rw [sort_eq_of_perm h]

theorem sortRun_step {x : Nat} {rest full : List Nat} (h : (x :: rest).Perm full) (Z : Nat) :
    sortRun rest (g x Z) ≤ sortRun full Z := by
  have := sortRun_front [x] rest Z
  simp only [run, List.singleton_append] at this
  rw [← sortRun_perm h]; exact this

/-- Any interleaving is at most the ascending order. -/
theorem sched4_le_sort : ∀ (n : Nat) (A B C D : List Nat), A.length + B.length + C.length + D.length = n →
    ∀ Z, sched4 A B C D Z ≤ sortRun (A ++ B ++ C ++ D) Z := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro A B C D hn Z
    rw [sched4]
    have h0 : Z ≤ sortRun (A ++ B ++ C ++ D) Z := le_run _ _
    refine Nat.max_le.mpr ⟨h0, Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨?_, ?_⟩⟩⟩⟩
    · split
      · rename_i hL
        obtain ⟨x, A', rfl⟩ : ∃ x A', A = x :: A' := by
          cases A with | nil => exact absurd rfl hL | cons x A' => exact ⟨x, A', rfl⟩
        refine Nat.le_trans (ih _ (by rw [← hn]; simp only [List.length_cons]; omega) A' B C D rfl _) (sortRun_step ?_ Z)
        simp
      · exact Nat.zero_le _
    · split
      · rename_i hL
        obtain ⟨x, B', rfl⟩ : ∃ x B', B = x :: B' := by
          cases B with | nil => exact absurd rfl hL | cons x B' => exact ⟨x, B', rfl⟩
        refine Nat.le_trans (ih _ (by rw [← hn]; simp only [List.length_cons]; omega) A B' C D rfl _) (sortRun_step ?_ Z)
        simpa [List.append_assoc] using (List.perm_middle (a := x) (l₁ := A) (l₂ := B' ++ C ++ D)).symm
      · exact Nat.zero_le _
    · split
      · rename_i hL
        obtain ⟨x, C', rfl⟩ : ∃ x C', C = x :: C' := by
          cases C with | nil => exact absurd rfl hL | cons x C' => exact ⟨x, C', rfl⟩
        refine Nat.le_trans (ih _ (by rw [← hn]; simp only [List.length_cons]; omega) A B C' D rfl _) (sortRun_step ?_ Z)
        simpa [List.append_assoc] using (List.perm_middle (a := x) (l₁ := A ++ B) (l₂ := C' ++ D)).symm
      · exact Nat.zero_le _
    · split
      · rename_i hL
        obtain ⟨x, D', rfl⟩ : ∃ x D', D = x :: D' := by
          cases D with | nil => exact absurd rfl hL | cons x D' => exact ⟨x, D', rfl⟩
        refine Nat.le_trans (ih _ (by rw [← hn]; simp only [List.length_cons]; omega) A B C D' rfl _) (sortRun_step ?_ Z)
        exact (List.perm_middle).symm
      · exact Nat.zero_le _

/-- A phase not above any phase of `D2` is better played first. -/
theorem g_run_exch (x : Nat) : ∀ (D2 : List Nat) (Z : Nat), (∀ d ∈ D2, x ≤ d) → g x (run D2 Z) ≤ run D2 (g x Z)
  | [], _, _ => Nat.le_refl _
  | d :: D2, Z, h => by
    simp only [run]
    refine Nat.le_trans (g_run_exch x D2 (g d Z) fun e he => h e (by simp [he])) (run_mono D2 ?_)
    exact swap' (h d (by simp)) Z

/-- Playing `D2` after the interleaving beats playing it before, when all chain phases are below it. -/
theorem sched4_exch (m : Nat) (D2 : List Nat) (hD : ∀ d ∈ D2, m ≤ d) : ∀ (n : Nat) (A B C D : List Nat),
    A.length + B.length + C.length + D.length = n → (∀ o ∈ A ++ B ++ C ++ D, o ≤ m) →
    ∀ Z, sched4 A B C D (run D2 Z) ≤ run D2 (sched4 A B C D Z) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro A B C D hn hm Z
    rw [sched4]
    refine Nat.max_le.mpr ⟨run_mono D2 (le_sched4 _ _ _ _ Z), Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨?_,
      Nat.max_le.mpr ⟨?_, ?_⟩⟩⟩⟩
    · split
      · rename_i hL
        obtain ⟨x, A', rfl⟩ : ∃ x A', A = x :: A' := by
          cases A with | nil => exact absurd rfl hL | cons x A' => exact ⟨x, A', rfl⟩
        have hx : x ≤ m := hm x (by simp)
        refine Nat.le_trans (sched4_mono' _ _ _ _ (g_run_exch x D2 Z fun d hd => Nat.le_trans hx (hD d hd))) ?_
        refine Nat.le_trans (ih _ (by rw [← hn]; simp only [List.length_cons]; omega) A' B C D rfl (fun o ho => hm o (by
          simp only [List.mem_append, List.mem_cons] at ho ⊢; rcases ho with ((h | h) | h) | h <;> simp [h])) _) ?_
        exact run_mono D2 (sched4_A x A' B C D Z)
      · exact Nat.zero_le _
    · split
      · rename_i hL
        obtain ⟨x, B', rfl⟩ : ∃ x B', B = x :: B' := by
          cases B with | nil => exact absurd rfl hL | cons x B' => exact ⟨x, B', rfl⟩
        have hx : x ≤ m := hm x (by simp)
        refine Nat.le_trans (sched4_mono' _ _ _ _ (g_run_exch x D2 Z fun d hd => Nat.le_trans hx (hD d hd))) ?_
        refine Nat.le_trans (ih _ (by rw [← hn]; simp only [List.length_cons]; omega) A B' C D rfl (fun o ho => hm o (by
          simp only [List.mem_append, List.mem_cons] at ho ⊢; rcases ho with ((h | h) | h) | h <;> simp [h])) _) ?_
        exact run_mono D2 (sched4_B x A B' C D Z)
      · exact Nat.zero_le _
    · split
      · rename_i hL
        obtain ⟨x, C', rfl⟩ : ∃ x C', C = x :: C' := by
          cases C with | nil => exact absurd rfl hL | cons x C' => exact ⟨x, C', rfl⟩
        have hx : x ≤ m := hm x (by simp)
        refine Nat.le_trans (sched4_mono' _ _ _ _ (g_run_exch x D2 Z fun d hd => Nat.le_trans hx (hD d hd))) ?_
        refine Nat.le_trans (ih _ (by rw [← hn]; simp only [List.length_cons]; omega) A B C' D rfl (fun o ho => hm o (by
          simp only [List.mem_append, List.mem_cons] at ho ⊢; rcases ho with ((h | h) | h) | h <;> simp [h])) _) ?_
        exact run_mono D2 (sched4_C x A B C' D Z)
      · exact Nat.zero_le _
    · split
      · rename_i hL
        obtain ⟨x, D', rfl⟩ : ∃ x D', D = x :: D' := by
          cases D with | nil => exact absurd rfl hL | cons x D' => exact ⟨x, D', rfl⟩
        have hx : x ≤ m := hm x (by simp)
        refine Nat.le_trans (sched4_mono' _ _ _ _ (g_run_exch x D2 Z fun d hd => Nat.le_trans hx (hD d hd))) ?_
        refine Nat.le_trans (ih _ (by rw [← hn]; simp only [List.length_cons]; omega) A B C D' rfl (fun o ho => hm o (by
          simp only [List.mem_append, List.mem_cons] at ho ⊢; rcases ho with ((h | h) | h) | h <;> simp [h])) _) ?_
        exact run_mono D2 (sched4_D x A B C D' Z)
      · exact Nat.zero_le _
