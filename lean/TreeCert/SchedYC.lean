import TreeCert.Op11

/-!
# Schedule potential for two quadrants `Y` (offset 1) and `C` (offset 3)

Openings #0, #1, #3: `Y`'s first move `(s0, b0)` kills every `C` tree at or above `(s0, b0 - 1)`;
the schedule's `Y`-open step applies that cut (`cutC`) and adds the cut-off `C` trees as tokens.
States are kept numerically: an opened quadrant `(C, Cr, R)` has columns `1..C` and rows `1..R`
over `s > Cr`.
-/

open Tree Phase MP

inductive QN where
  | unop
  | opn (Cc Cr R : Nat)

def QN.flag : QN → Nat
  | .unop => 1
  | .opn _ _ _ => 0

def QN.size : QN → Nat
  | .unop => 0
  | .opn Cc _ R => Cc + R

/-- `C` after `Y`'s first move at `(s0, x0 + 1)`: points with `s ≥ s0`, `x ≥ x0` are gone. -/
def cutC (Cs : QN) (s0 x0 : Nat) : QN × Nat :=
  match Cs with
  | .unop => (.opn (s0 - 1) (s0 - 1) (x0 - 1), 0)
  | .opn Cc Cr R => (.opn (min Cc (s0 - 1)) Cr (min R (x0 - 1)),
      (Cc + 1 - s0) * (x0 - 1) + (R + 1 - x0) * (s0 - 1 - Cr))

theorem cutC_flag (Cs : QN) (s0 x0 : Nat) : (cutC Cs s0 x0).1.flag ≤ Cs.flag := by
  cases Cs <;> simp [cutC, QN.flag]

theorem cutC_size (Cc Cr R s0 x0 : Nat) : (cutC (.opn Cc Cr R) s0 x0).1.size ≤ Cc + R := by
  simp [cutC, QN.size]; omega

def bestYC (Cs Ys : QN) (Z : Nat) : Nat :=
  max Z (max
    (match Cs with
      | .unop => maxList ((openPairs 3 Z).map fun ab => bestYC (.opn (ab.1 - 1) (ab.1 - 1) (ab.2 - 1)) Ys (Z + 1))
      | .opn Cc Cr R =>
        max (if 0 < R then bestYC (.opn Cc Cr (R - 1)) Ys (g (R + 3 + Cr) Z) else 0)
          (if 0 < Cc then bestYC (.opn (Cc - 1) Cr R) Ys (g (Cc + 3) Z) else 0))
    (match Ys with
      | .unop => maxList ((openPairs 1 Z).map fun ab =>
          bestYC (cutC Cs ab.1 (ab.2 - 1)).1 (.opn (ab.1 - 1) (ab.1 - 1) (ab.2 - 1)) (Z + 1 + (cutC Cs ab.1 (ab.2 - 1)).2))
      | .opn Yc Yr R =>
        max (if 0 < R then bestYC Cs (.opn Yc Yr (R - 1)) (g (R + 1 + Yr) Z) else 0)
          (if 0 < Yc then bestYC Cs (.opn (Yc - 1) Yr R) (g (Yc + 1) Z) else 0)))
termination_by (Cs.flag + Ys.flag, Cs.size + Ys.size)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp [QN.flag]; done)
    | (apply Prod.Lex.left; have := cutC_flag Cs ab.1 (ab.2 - 1); simp [QN.flag] at *; omega)
    | (apply Prod.Lex.right; simp [QN.size] at *; omega)

theorem le_bestYC (Cs Ys : QN) (Z : Nat) : Z ≤ bestYC Cs Ys Z := by
  unfold bestYC; exact Nat.le_max_left _ _

theorem bestYC_Copen (Ys : QN) (Z a b : Nat) (h : (a, b) ∈ openPairs 3 Z) :
    bestYC (.opn (a - 1) (a - 1) (b - 1)) Ys (Z + 1) ≤ bestYC .unop Ys Z := by
  conv => rhs; unfold bestYC
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_left _ _)
  exact le_maxList (List.mem_map.mpr ⟨(a, b), h, rfl⟩)

theorem bestYC_Crow (Ys : QN) (Cc Cr R Z : Nat) (hR : 0 < R) :
    bestYC (.opn Cc Cr (R - 1)) Ys (g (R + 3 + Cr) Z) ≤ bestYC (.opn Cc Cr R) Ys Z := by
  conv => rhs; unfold bestYC
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_left _ _)
  refine Nat.le_trans ?_ (Nat.le_max_left _ _)
  simp [hR]

theorem bestYC_Ccol (Ys : QN) (Cc Cr R Z : Nat) (hC : 0 < Cc) :
    bestYC (.opn (Cc - 1) Cr R) Ys (g (Cc + 3) Z) ≤ bestYC (.opn Cc Cr R) Ys Z := by
  conv => rhs; unfold bestYC
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_left _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  simp [hC]

theorem bestYC_Yopen (Cs : QN) (Z a b : Nat) (h : (a, b) ∈ openPairs 1 Z) :
    bestYC (cutC Cs a (b - 1)).1 (.opn (a - 1) (a - 1) (b - 1)) (Z + 1 + (cutC Cs a (b - 1)).2) ≤
      bestYC Cs .unop Z := by
  conv => rhs; unfold bestYC
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  exact le_maxList (List.mem_map.mpr ⟨(a, b), h, rfl⟩)

theorem bestYC_Yrow (Cs : QN) (Yc Yr R Z : Nat) (hR : 0 < R) :
    bestYC Cs (.opn Yc Yr (R - 1)) (g (R + 1 + Yr) Z) ≤ bestYC Cs (.opn Yc Yr R) Z := by
  conv => rhs; unfold bestYC
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_left _ _)
  simp [hR]

theorem bestYC_Ycol (Cs : QN) (Yc Yr R Z : Nat) (hC : 0 < Yc) :
    bestYC Cs (.opn (Yc - 1) Yr R) (g (Yc + 1) Z) ≤ bestYC Cs (.opn Yc Yr R) Z := by
  conv => rhs; unfold bestYC
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  simp [hC]

theorem bestYC_mono (Cs Ys : QN) {Z Z' : Nat} (h : Z ≤ Z') : bestYC Cs Ys Z ≤ bestYC Cs Ys Z' := by
  unfold bestYC
  refine max_le_max' h (max_le_max' ?_ ?_)
  · cases Cs with
    | unop =>
      exact maxList_mono (openPairs_mono h) fun ab => bestYC_mono _ _ (by omega)
    | opn Cc Cr R =>
      refine max_le_max' ?_ ?_
      · split
        · exact bestYC_mono _ _ (g_mono _ h)
        · exact Nat.le_refl _
      · split
        · exact bestYC_mono _ _ (g_mono _ h)
        · exact Nat.le_refl _
  · cases Ys with
    | unop =>
      exact maxList_mono (openPairs_mono h) fun ab => bestYC_mono _ _ (by omega)
    | opn Yc Yr R =>
      refine max_le_max' ?_ ?_
      · split
        · exact bestYC_mono _ _ (g_mono _ h)
        · exact Nat.le_refl _
      · split
        · exact bestYC_mono _ _ (g_mono _ h)
        · exact Nat.le_refl _
termination_by (Cs.flag + Ys.flag, Cs.size + Ys.size)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp [QN.flag]; done)
    | (apply Prod.Lex.left; have := cutC_flag Cs ab.1 (ab.2 - 1); simp [QN.flag] at *; omega)
    | (apply Prod.Lex.right; simp [QN.size] at *; omega)

theorem bestYC_mono' (Cs Ys : QN) {Z Z' : Nat} (h : Z ≤ Z') : bestYC Cs Ys Z ≤ bestYC Cs Ys Z' :=
  bestYC_mono Cs Ys h

/-- Playing the top `n` rows of `C` first. -/
theorem bestYC_Crows (Ys : QN) (Cc Cr : Nat) : ∀ (n R Z : Nat), n ≤ R →
    bestYC (.opn Cc Cr (R - n)) Ys (run (chain (R + 3 + Cr) 1 n) Z) ≤ bestYC (.opn Cc Cr R) Ys Z
  | 0, R, Z, _ => by simp [chain, run]
  | n + 1, R, Z, h => by
    have := bestYC_Crows Ys Cc Cr n (R - 1) (g (R + 3 + Cr) Z) (by omega)
    rw [show R - 1 - n = R - (n + 1) by omega, show R - 1 + 3 + Cr = R + 3 + Cr - 1 by omega] at this
    exact Nat.le_trans this (bestYC_Crow Ys Cc Cr R Z (by omega))

theorem bestYC_Ccols (Ys : QN) (Cr R : Nat) : ∀ (n Cc Z : Nat), n ≤ Cc →
    bestYC (.opn (Cc - n) Cr R) Ys (run (chain (Cc + 3) 1 n) Z) ≤ bestYC (.opn Cc Cr R) Ys Z
  | 0, Cc, Z, _ => by simp [chain, run]
  | n + 1, Cc, Z, h => by
    have := bestYC_Ccols Ys Cr R n (Cc - 1) (g (Cc + 3) Z) (by omega)
    rw [show Cc - 1 - n = Cc - (n + 1) by omega, show Cc - 1 + 3 = Cc + 3 - 1 by omega] at this
    exact Nat.le_trans this (bestYC_Ccol Ys Cc Cr R Z (by omega))

theorem bestYC_Yrows (Cs : QN) (Yc Yr : Nat) : ∀ (n R Z : Nat), n ≤ R →
    bestYC Cs (.opn Yc Yr (R - n)) (run (chain (R + 1 + Yr) 1 n) Z) ≤ bestYC Cs (.opn Yc Yr R) Z
  | 0, R, Z, _ => by simp [chain, run]
  | n + 1, R, Z, h => by
    have := bestYC_Yrows Cs Yc Yr n (R - 1) (g (R + 1 + Yr) Z) (by omega)
    rw [show R - 1 - n = R - (n + 1) by omega, show R - 1 + 1 + Yr = R + 1 + Yr - 1 by omega] at this
    exact Nat.le_trans this (bestYC_Yrow Cs Yc Yr R Z (by omega))

theorem bestYC_Ycols (Cs : QN) (Yr R : Nat) : ∀ (n Yc Z : Nat), n ≤ Yc →
    bestYC Cs (.opn (Yc - n) Yr R) (run (chain (Yc + 1) 1 n) Z) ≤ bestYC Cs (.opn Yc Yr R) Z
  | 0, Yc, Z, _ => by simp [chain, run]
  | n + 1, Yc, Z, h => by
    have := bestYC_Ycols Cs Yr R n (Yc - 1) (g (Yc + 1) Z) (by omega)
    rw [show Yc - 1 - n = Yc - (n + 1) by omega, show Yc - 1 + 1 = Yc + 1 - 1 by omega] at this
    exact Nat.le_trans this (bestYC_Ycol Cs Yc Yr R Z (by omega))
