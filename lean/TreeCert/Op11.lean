import TreeCert.SchedQ

/-!
# Opening #11 (third tree `V(2;2,2)`): plane 1, the quadrant `V(s;x,1)` and the paths

The quadrant is taken with all `s ≥ 1` (offset 1; the points with `s = 1` lie in plane 1 and are
never alive as quadrant trees, which only enlarges the relaxation). Potential: the best schedule
(`schedU`/`schedO`), doubled for the paths.
-/

open Tree Phase MP

def o11 : List Tree := openings97.getD 11 []

def B11 : List Box :=
  [⟨.leaf, [0], [0]⟩, ⟨.bin .leaf .leaf, [0, 0, 0], [1, 2]⟩,
    ⟨.bin .leaf .leaf, [1, 0, 0], [1]⟩, ⟨.bin .leaf .leaf, [2, 0, 0], [1]⟩, ⟨.bin .leaf .leaf, [3, 0, 0], [1]⟩,
    ⟨.bin .leaf .leaf, [4, 0, 0], [1]⟩, ⟨.bin .leaf .leaf, [5, 0, 0], [1]⟩,
    ⟨.bin .leaf .leaf, [0, 0, 0], [0, 1]⟩]

theorem hB11 : pruneBoxes (genBoxes o11 6 7) = B11 := by native_decide
theorem hT11 : T1s ∈ o11 := by native_decide
theorem hdead11 : deadAt o11 7 = true := by native_decide
theorem hcov11 : skelCovered o11 6 7 B11 = true := by native_decide
theorem hwf11 : B11.all (Box.wf 6) = true := by native_decide

noncomputable def k11 : Model o11 := skelModel o11 hT11 6 7 (by decide) B11 hdead11 hcov11 hwf11

/-- The quadrant tree `V(s;x,1)`. -/
def Q3 (s x : Nat) : Tree := build (.bin .leaf .leaf) [s - 1, x - 1, 0]

/-- The kinds of allowed trees, in the skeleton coordinates. -/
theorem info11 {t : Tree} (ht : Alive o11 t) :
    ((k11.pt t).1 = 0 ∧ 1 ≤ (k11.pt t).2.1 ∧ Equiv t (pth ((k11.pt t).2.1 - 1)) ∧ t.size = (k11.pt t).2.1 ∧
      (k11.pt t).2.2 = 0) ∨
    ((k11.pt t).1 = 1 ∧ 1 ≤ (k11.pt t).2.2 ∧ (k11.pt t).2.2 ≤ (k11.pt t).2.1 ∧
      t.size = 1 + (k11.pt t).2.1 + (k11.pt t).2.2 ∧ Equiv t (V3 1 (k11.pt t).2.1 (k11.pt t).2.2)) ∨
    (2 ≤ (k11.pt t).1 ∧ (k11.pt t).1 ≤ 6 ∧ 1 ≤ (k11.pt t).2.1 ∧ (k11.pt t).2.2 = 0 ∧
      t.size = (k11.pt t).1 + 1 + (k11.pt t).2.1 ∧ Equiv t (Q3 (k11.pt t).1 (k11.pt t).2.1)) ∨
    ((k11.pt t).1 = 7 ∧ 1 ≤ (k11.pt t).2.1 ∧ 1 ≤ (k11.pt t).2.2 ∧
      t.size = 1 + (k11.pt t).2.1 + (k11.pt t).2.2 ∧ Equiv t (Q3 (k11.pt t).2.1 (k11.pt t).2.2)) := by
  obtain ⟨b, k, s, ks, h⟩ := skInfo hT11 (by decide : 1 ≤ 7) hdead11 hcov11 hwf11 ht
  have hin := k11.in_fam t ht
  have hpt : k11.pt t = skPt 6 B11 t := rfl
  have hk8 : k < 8 := h.hk
  have hb := h.hb
  rw [hpt] at hin ⊢
  have hfst := skPt_fst h
  have hfam : k11.fams.getD (skPt 6 B11 t).1 dfltFam = b.fspec := by
    show (B11.map Box.fspec).getD _ dfltFam = _
    rw [hfst, fams_getD h.hk, hb]
  rw [hfam] at hin
  rcases (by omega : k = 0 ∨ k = 1 ∨ (2 ≤ k ∧ k ≤ 6) ∨ k = 7) with rfl | rfl | ⟨hk2, hk6⟩ | rfl
  · left
    have hp := skel_path_info (C := 6) (boxes := B11) (pk := 0) (by decide) rfl rfl h hfst
    have hbv : b = ⟨.leaf, [0], [0]⟩ := by rw [← hb]; rfl
    subst hbv
    simp only [Box.fspec, Box.off, InFam, List.length_singleton, Shape.nv] at hin
    exact ⟨hfst, hin.1, hp, by simpa using hin.2.2, hin.2.1⟩
  · right; left
    have hbv : b = ⟨.bin .leaf .leaf, [0, 0, 0], [1, 2]⟩ := by rw [← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, rfl⟩ : ∃ k0 k1 k2, ks = [k0, k1, k2] := by
      match ks, hlen with | [k0, k1, k2], _ => exact ⟨k0, k1, k2, rfl⟩
    have h0 := h.agree 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    subst h0
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin ⊢
    rw [fspec_V] at hin
    simp only [InFam, List.getD_cons_succ, List.getD_cons_zero] at hin ⊢
    refine ⟨trivial, by omega, by omega, by omega, ?_⟩
    have he := h.equiv
    unfold V3
    rw [show k1 + 1 - 1 = k1 by omega, show k2 + 1 - 1 = k2 by omega]
    exact he
  · right; right; left
    obtain ⟨b0, hbv, hb0⟩ : ∃ b0, b = ⟨.bin .leaf .leaf, [b0, 0, 0], [1]⟩ ∧ b0 + 1 = k := by
      rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨_, by rw [← hb]; rfl, rfl⟩
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, rfl⟩ : ∃ k0 k1 k2, ks = [k0, k1, k2] := by
      match ks, hlen with | [k0, k1, k2], _ => exact ⟨k0, k1, k2, rfl⟩
    have h0 := h.agree 0 (by simp)
    have h2 := h.agree 2 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h2
    subst h0 h2
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hfst ⊢
    have hfs : (⟨.bin .leaf .leaf, [k0, 0, 0], [1]⟩ : Box).fspec = ⟨.ray, k0 + 2⟩ := by
      simp only [Box.fspec, List.length_singleton, Box.off, Shape.nv, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil]
      congr 1; omega
    rw [hfs] at hin
    simp only [InFam, List.getD_cons_zero, List.getD_cons_succ] at hin hfst ⊢
    refine ⟨by omega, by omega, by omega, trivial, by omega, ?_⟩
    have he := h.equiv
    unfold Q3
    rw [show k1 + 1 - 1 = k1 by omega, show k - 1 = k0 by omega]
    exact he
  · right; right; right
    have hbv : b = ⟨.bin .leaf .leaf, [0, 0, 0], [0, 1]⟩ := by rw [← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, rfl⟩ : ∃ k0 k1 k2, ks = [k0, k1, k2] := by
      match ks, hlen with | [k0, k1, k2], _ => exact ⟨k0, k1, k2, rfl⟩
    have h2 := h.agree 2 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h2
    subst h2
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hfst ⊢
    have hfs : (⟨.bin .leaf .leaf, [0, 0, 0], [0, 1]⟩ : Box).fspec = ⟨.quad, 1⟩ := rfl
    rw [hfs] at hin
    simp only [InFam, List.getD_cons_zero, List.getD_cons_succ] at hin hfst ⊢
    refine ⟨trivial, by omega, by omega, by omega, ?_⟩
    have he := h.equiv
    unfold Q3
    rw [show k0 + 1 - 1 = k0 by omega, show k1 + 1 - 1 = k1 by omega]
    exact he

/-! ## Quadrant coordinates -/

def isQ (p : Pt) : Prop := 2 ≤ p.1 ∧ p.1 ≤ 7

/-- Quadrant coordinates `(s, x)` of a quadrant point, as a token key `(99, s, x)`. -/
def qk (p : Pt) : Pt := if p.1 = 7 then (99, p.2.1, p.2.2) else (99, p.1, p.2.1)

theorem infoQ {t : Tree} (ht : Alive o11 t) (hq : isQ (k11.pt t)) :
    (qk (k11.pt t)).1 = 99 ∧ 1 ≤ (qk (k11.pt t)).2.1 ∧ 1 ≤ (qk (k11.pt t)).2.2 ∧
      t.size = (qk (k11.pt t)).2.1 + (qk (k11.pt t)).2.2 + 1 ∧
      Equiv t (Q3 (qk (k11.pt t)).2.1 (qk (k11.pt t)).2.2) := by
  unfold isQ at hq
  rcases info11 ht with h | h | ⟨h2, h6, ha, -, hs, he⟩ | ⟨h7, ha, hb, hs, he⟩
  · omega
  · omega
  · have : (k11.pt t).1 ≠ 7 := by omega
    simp only [qk, this, ite_false]
    exact ⟨trivial, by omega, ha, by omega, he⟩
  · simp only [qk, h7, ite_true]
    exact ⟨trivial, ha, hb, by omega, he⟩

theorem Q3_le {s x s' x' : Nat} (hs : s ≤ s') (hx : x ≤ x') : Emb (Q3 s x) (Q3 s' x') := by
  unfold Q3
  refine emb_build _ ⟨rfl, fun i => ?_⟩
  match i with
  | 0 => simp; omega
  | 1 => simp; omega
  | i + 2 => simp

theorem pth_le_Q3 {v s x : Nat} (hv : v ≤ s + x) (hs : 1 ≤ s) (hx : 1 ≤ x) : Emb (pth (v - 1)) (Q3 s x) := by
  have hr := emb_pth_root (.bin .leaf .leaf) [s - 1, x - 1, 0] rfl 1 (by decide) (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hr
  exact Emb.trans (emb_pth (by omega)) hr

def rectQ (s1 n x1 m : Nat) : List Pt :=
  (List.range n).flatMap fun i => (List.range m).map fun j => (99, s1 + i, x1 + j)

theorem length_rectQ (s1 n x1 m : Nat) : (rectQ s1 n x1 m).length = n * m := by
  unfold rectQ
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [Nat.succ_mul]

theorem mem_rectQ {s1 n x1 m s x : Nat} (h1 : s1 ≤ s) (h2 : s < s1 + n) (h3 : x1 ≤ x) (h4 : x < x1 + m) :
    ((99 : Nat), s, x) ∈ rectQ s1 n x1 m := by
  unfold rectQ
  exact List.mem_flatMap.mpr ⟨s - s1, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨x - x1, List.mem_range.mpr (by omega), by
      simp only [Prod.mk.injEq]; exact ⟨trivial, by omega, by omega⟩⟩⟩

/-! ## The relaxed game of #11 -/

inductive QS where
  | unop
  | opn (C Cr R : Nat)

structure QG where
  r1 : Option Nat
  q : QS
  paths : Bool
  extra : List Pt

namespace QG

def ps (s : QG) : PSt := match s.r1 with
  | none => .full
  | some r => .rows (rows 1 (some r) 0)

def S (s : QG) (N : Nat) : Nat :=
  match s.q with
  | .unop => schedU 1 s.ps N
  | .opn C Cr R => schedO s.ps (chain (R + 1 + Cr) 1 R) (chain (C + 1) 1 C) N

def phi (s : QG) (M : Nat) : Nat := (if s.paths then 2 else 1) * s.S (M + s.extra.length) - M

def QLive (q : QS) (sx : Nat × Nat) : Prop :=
  match q with
  | .unop => True
  | .opn C Cr R => sx.1 ≤ C ∨ (Cr < sx.1 ∧ sx.2 ≤ R)

def Live (s : QG) (t : Tree) : Prop :=
  k11.pt t ∈ s.extra ∨ (isQ (k11.pt t) ∧ qk (k11.pt t) ∈ s.extra) ∨ (s.paths = true ∧ (k11.pt t).1 = 0) ∨
    ((k11.pt t).1 = 1 ∧ MS.alive s.r1 (k11.pt t).2.2) ∨
    (isQ (k11.pt t) ∧ QLive s.q ((qk (k11.pt t)).2.1, (qk (k11.pt t)).2.2))

def Ok (s : QG) (N : Nat) : Prop :=
  SOK 1 N s.r1 ∧ match s.q with
    | .unop => True
    | .opn C Cr R => C ≤ Cr ∧ R + 1 + Cr ≤ N ∧ C + 1 ≤ N

theorem le_S (s : QG) (N : Nat) : N ≤ s.S N := by
  unfold S ps
  cases s.q <;> cases s.r1 <;> simp only [schedU, schedO] <;>
    first | exact le_schedUF _ _ | exact le_schedUR _ _ _ | exact le_schedF _ _ _ | exact le_schedR _ _ _ _

theorem S_mono (s : QG) {N N' : Nat} (h : N ≤ N') : s.S N ≤ s.S N' := by
  unfold S ps
  cases s.q <;> cases s.r1 <;> simp only [schedU, schedO] <;>
    first | exact schedUF_mono _ h | exact schedUR_mono _ _ h | exact schedF_mono' _ _ h | exact schedR_mono' _ _ _ h

end QG

def Rel11 (A : Tree → Prop) (s : QG) : Prop := (∀ t, A t → Alive o11 t) ∧ ∀ t, A t → s.Live t

theorem pt_le7 {t : Tree} (ht : Alive o11 t) : (k11.pt t).1 ≤ 7 := by
  rcases info11 ht with h | h | h | h <;> omega

theorem step11_tok (A : Tree → Prop) (s : QG) (M : Nat) (hok : s.Ok (M + s.extra.length)) (hrel : Rel11 A s)
    (t : Tree) (ht : A t) (e : Pt) (he : e ∈ s.extra)
    (hkill : ∀ t', A t' → ¬ Emb t t' → (k11.pt t' = e → False) ∧ (isQ (k11.pt t') → qk (k11.pt t') = e → False)) :
    ∃ s' : QG, s'.Ok (M + 1 + s'.extra.length) ∧ Rel11 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hlen := List.length_erase_of_mem he
  have hpos : 0 < s.extra.length := List.length_pos_of_mem he
  have eN : M + 1 + (s.extra.erase e).length = M + s.extra.length := by omega
  refine ⟨{ s with extra := s.extra.erase e }, ?_, ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · show QG.Ok _ (M + 1 + (s.extra.erase e).length)
    rw [eN]; exact hok
  · have hk := hkill t' h hne
    rcases hrel.2 t' h with hx | ⟨hq, hx⟩ | hr
    · exact Or.inl ((List.mem_erase_of_ne fun h' => hk.1 h').mpr hx)
    · exact Or.inr (Or.inl ⟨hq, (List.mem_erase_of_ne fun h' => hk.2 hq h').mpr hx⟩)
    · exact Or.inr (Or.inr hr)
  · show (if s.paths then 2 else 1) * QG.S _ (M + 1 + (s.extra.erase e).length) - (M + 1) + 1 ≤
      (if s.paths then 2 else 1) * s.S (M + s.extra.length) - M
    rw [eN]
    have : QG.S { s with extra := s.extra.erase e } = s.S := rfl
    rw [this]
    have := s.le_S (M + s.extra.length)
    split <;> omega

/-- Playing the removed top plane rows first: the plane part of a plane move. -/
theorem planeS (s : QG) (y K N : Nat) (hy : 1 ≤ y) (hok : SOK 1 N s.r1) (hyN : 1 + 2 * y ≤ N)
    (hg : N + 1 + K ≤ run (drows 1 y s.r1 N) N) :
    QG.S { s with r1 := cut y s.r1 } (N + 1 + K) ≤ s.S N := by
  have hsplit := rows_split 1 y s.r1 N hy (fun hn => by rw [hn]; show y - 1 ≤ (N - 1) / 2; omega)
  have hcut : ∀ Z, rows 1 (cut y s.r1) Z = rows 1 (cut y s.r1) 0 := fun Z => by cases s.r1 <;> rfl
  have hps : QG.ps { s with r1 := cut y s.r1 } = .rows (rows 1 (cut y s.r1) 0) := by
    simp only [QG.ps]; cases s.r1 <;> rfl
  unfold QG.S
  rw [hps]
  simp only
  cases hq : s.q with
  | unop =>
    simp only [schedU]
    have key : schedUR 1 (rows 1 (cut y s.r1) 0) (N + 1 + K) ≤ schedUR 1 (rows 1 s.r1 N) N := by
      rw [hsplit]
      exact Nat.le_trans (schedUR_mono 1 _ hg) (schedUR_prefL 1 _ _ N)
    cases hr : s.r1 with
    | none =>
      simp only [QG.ps, hr, schedU]
      rw [hr] at key
      exact Nat.le_trans key (schedUF_enter 1 N)
    | some r =>
      simp only [QG.ps, hr, schedU]
      rw [hr] at key
      exact key
  | opn C Cr R =>
    simp only [schedO]
    have key : schedR (rows 1 (cut y s.r1) 0) (chain (R + 1 + Cr) 1 R) (chain (C + 1) 1 C) (N + 1 + K) ≤
        schedR (rows 1 s.r1 N) (chain (R + 1 + Cr) 1 R) (chain (C + 1) 1 C) N := by
      rw [hsplit]
      exact Nat.le_trans (schedR_mono' _ _ _ hg) (schedR_prefL _ _ _ _ N)
    cases hr : s.r1 with
    | none =>
      simp only [QG.ps, hr, schedO]
      rw [hr] at key
      exact Nat.le_trans key (schedF_enter _ _ N)
    | some r =>
      simp only [QG.ps, hr, schedO]
      rw [hr] at key
      exact key

theorem info11_plane {t : Tree} (ht : Alive o11 t) (h1 : (k11.pt t).1 = 1) :
    1 ≤ (k11.pt t).2.2 ∧ (k11.pt t).2.2 ≤ (k11.pt t).2.1 ∧ t.size = 1 + (k11.pt t).2.1 + (k11.pt t).2.2 ∧
      Equiv t (V3 1 (k11.pt t).2.1 (k11.pt t).2.2) := by
  rcases info11 ht with h | h | h | h
  · omega
  · exact h.2
  · omega
  · omega

theorem info11_path {t : Tree} (ht : Alive o11 t) (h0 : (k11.pt t).1 = 0) :
    1 ≤ (k11.pt t).2.1 ∧ Equiv t (pth ((k11.pt t).2.1 - 1)) ∧ t.size = (k11.pt t).2.1 ∧ (k11.pt t).2.2 = 0 := by
  rcases info11 ht with h | h | h | h
  · exact h.2
  · omega
  · omega
  · omega

theorem step11_plane (A : Tree → Prop) (s : QG) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel11 A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (h1 : (k11.pt t).1 = 1)
    (hal : MS.alive s.r1 (k11.pt t).2.2) :
    ∃ s' : QG, s'.Ok (M + 1 + s'.extra.length) ∧ Rel11 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨hy, hxy, hts, he⟩ := info11_plane hto h1
  generalize hx : (k11.pt t).2.1 = x at hxy hts he
  generalize hyy : (k11.pt t).2.2 = y at hy hxy hts hal he
  obtain ⟨hok1, hokq⟩ := hok
  generalize hN : M + s.extra.length = N at hok1 hokq
  have hlegal : 1 + x + y ≤ N := by omega
  refine ⟨{ s with r1 := cut y s.r1, extra := s.extra ++ tokRows 1 x y (nT x y s.r1) }, ⟨?_, ?_⟩,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · exact SOK.mono (SOK_cut hok1 (by omega)) (by simp only [List.length_append]; omega)
  · simp only
    cases hq : s.q with
    | unop => trivial
    | opn C Cr R => rw [hq] at hokq; simp only [List.length_append]; omega
  · rcases hrel.2 t' h with hx' | ⟨hq, hx'⟩ | hp | ⟨h1', hal'⟩ | hq
    · exact Or.inl (List.mem_append_left _ hx')
    · exact Or.inr (Or.inl ⟨hq, List.mem_append_left _ hx'⟩)
    · exact Or.inr (Or.inr (Or.inl hp))
    · obtain ⟨hb1, hba, -, he'⟩ := info11_plane (hrel.1 t' h) h1'
      by_cases hby : (k11.pt t').2.2 < y
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1', alive_cut hal' hby⟩)))
      · have hax : (k11.pt t').2.1 < x := Classical.byContradiction fun hc =>
          hne (Equiv.trans3 he he' (emb_build _ ⟨rfl, fun i => by
            match i with
            | 0 => simp
            | 1 => simp; omega
            | 2 => simp; omega
            | i + 3 => simp⟩))
        refine Or.inl (List.mem_append_right _ ?_)
        rcases e : k11.pt t' with ⟨k', a', b'⟩
        rw [e] at h1' hal' hb1 hba hax hby
        simp only at h1' hal' hb1 hba hax hby
        subst h1'
        rw [mem_tokRows]
        cases er : s.r1 with
        | none => simp only [nT]; exact ⟨trivial, by omega, by omega, hba, hax⟩
        | some r =>
          rw [er] at hal'; simp only [MS.alive] at hal'
          simp only [nT]; exact ⟨trivial, by omega, by omega, hba, hax⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr hq)))
  · show (if s.paths then 2 else 1) * QG.S _ (M + 1 + (s.extra ++ tokRows 1 x y (nT x y s.r1)).length) - (M + 1) + 1 ≤
      (if s.paths then 2 else 1) * s.S (M + s.extra.length) - M
    rw [List.length_append, length_tokRows_nT', hN]
    have hg := plast' 1 x y N s.r1 hy hxy hlegal hok1 hal
    have hp := planeS s y (tok x y s.r1) N hy hok1 (by omega) hg
    have e1 : M + 1 + (s.extra.length + tok x y s.r1) = N + 1 + tok x y s.r1 := by omega
    rw [e1]
    have : QG.S { s with r1 := cut y s.r1, extra := s.extra ++ tokRows 1 x y (nT x y s.r1) } =
      QG.S { s with r1 := cut y s.r1 } := rfl
    rw [this]
    have := QG.le_S { s with r1 := cut y s.r1 } (N + 1 + tok x y s.r1)
    split <;> omega

theorem qk_ne {t : Tree} (ht : Alive o11 t) (e : Pt) (he : e.1 = 99) : k11.pt t ≠ e := by
  intro h; have := pt_le7 ht; rw [h, he] at this; omega

theorem schedU_open (p : PSt) (N a b : Nat) (hmem : (a, b) ∈ openPairs 1 N) :
    schedO p (qRows 1 a b) (qCols 1 a) (N + 1) ≤ schedU 1 p N := by
  cases p with
  | full => exact schedUF_open 1 N a b hmem
  | rows L => exact schedUR_open 1 L N a b hmem

theorem step11_open (A : Tree → Prop) (s : QG) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel11 A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (hq : isQ (k11.pt t)) (hu : s.q = .unop) :
    ∃ s' : QG, s'.Ok (M + 1 + s'.extra.length) ∧ Rel11 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨-, ha1, hb1, hts, he⟩ := infoQ hto hq
  generalize ha : (qk (k11.pt t)).2.1 = a at ha1 hts he
  generalize hb : (qk (k11.pt t)).2.2 = b at hb1 hts he
  obtain ⟨hok1, -⟩ := hok
  generalize hN : M + s.extra.length = N at hok1
  refine ⟨{ s with q := .opn (a - 1) (a - 1) (b - 1) }, ⟨SOK.mono hok1 (show N ≤ M + 1 + s.extra.length by omega),
    show a - 1 ≤ a - 1 ∧ b - 1 + 1 + (a - 1) ≤ M + 1 + s.extra.length ∧ a - 1 + 1 ≤ M + 1 + s.extra.length by omega⟩,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · rcases hrel.2 t' h with hx' | hx' | hp | hpl | ⟨hq', -⟩
    · exact Or.inl hx'
    · exact Or.inr (Or.inl hx')
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hpl)))
    · obtain ⟨-, ha1', hb1', -, he'⟩ := infoQ (hrel.1 t' h) hq'
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hq', ?_⟩)))
      show _ ≤ a - 1 ∨ (a - 1 < _ ∧ _ ≤ b - 1)
      simp only
      by_cases h1 : (qk (k11.pt t')).2.1 ≤ a - 1
      · exact Or.inl h1
      · by_cases h2 : (qk (k11.pt t')).2.2 ≤ b - 1
        · exact Or.inr ⟨by omega, h2⟩
        · exact absurd (Equiv.trans3 he he' (Q3_le (by omega) (by omega))) hne
  · show (if s.paths then 2 else 1) * QG.S _ (M + 1 + s.extra.length) - (M + 1) + 1 ≤
      (if s.paths then 2 else 1) * s.S (M + s.extra.length) - M
    rw [hN]
    have hmem : (a, b) ∈ openPairs 1 N := mem_openPairs.mpr ⟨ha1, hb1, by omega⟩
    have key : QG.S { s with q := .opn (a - 1) (a - 1) (b - 1) } (N + 1) ≤ s.S N := by
      unfold QG.S
      rw [hu]
      simp only
      have e1 : chain (b - 1 + 1 + (a - 1)) 1 (b - 1) = qRows 1 a b := rfl
      have e2 : chain (a - 1 + 1) 1 (a - 1) = qCols 1 a := rfl
      rw [e1, e2]
      exact schedU_open s.ps N a b hmem
    have := QG.le_S { s with q := .opn (a - 1) (a - 1) (b - 1) } (N + 1)
    rw [show M + 1 + s.extra.length = N + 1 by omega]
    split <;> omega

/-- Removing prefixes of both quadrant chains. -/
theorem schedO_pref2 (p : PSt) (DR R DC C : List Nat) (Z : Nat) :
    schedO p R C (run DC (run DR Z)) ≤ schedO p (DR ++ R) (DC ++ C) Z := by
  cases p with
  | full => exact Nat.le_trans (schedF_prefC R DC C _) (schedF_prefR DR R (DC ++ C) Z)
  | rows L => exact Nat.le_trans (schedR_prefC L R DC C _) (schedR_prefR L DR R (DC ++ C) Z)

theorem schedO_mono (p : PSt) (R C : List Nat) {Z Z' : Nat} (h : Z ≤ Z') : schedO p R C Z ≤ schedO p R C Z' := by
  cases p with
  | full => exact schedF_mono' R C h
  | rows L => exact schedR_mono' L R C h

theorem step11_row (A : Tree → Prop) (s : QG) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel11 A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (hq : isQ (k11.pt t)) (C Cr R : Nat)
    (hu : s.q = .opn C Cr R) (hrow : Cr < (qk (k11.pt t)).2.1 ∧ (qk (k11.pt t)).2.2 ≤ R) :
    ∃ s' : QG, s'.Ok (M + 1 + s'.extra.length) ∧ Rel11 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨-, ha1, hb1, hts, he⟩ := infoQ hto hq
  generalize ha : (qk (k11.pt t)).2.1 = a at ha1 hts he hrow
  generalize hb : (qk (k11.pt t)).2.2 = b at hb1 hts he hrow
  obtain ⟨hok1, hokq⟩ := hok
  rw [hu] at hokq
  obtain ⟨hC, hR, hC1⟩ := hokq
  generalize hN : M + s.extra.length = N at hok1 hR hC1
  let toks := rectQ (Cr + 1) (a - Cr - 1) b (R - b + 1)
  refine ⟨{ s with q := .opn C Cr (b - 1), extra := s.extra ++ toks },
    ⟨SOK.mono hok1 (by simp only [List.length_append]; omega), by simp only [List.length_append]; omega⟩,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · rcases hrel.2 t' h with hx' | ⟨hq', hx'⟩ | hp | hpl | ⟨hq', hl⟩
    · exact Or.inl (List.mem_append_left _ hx')
    · exact Or.inr (Or.inl ⟨hq', List.mem_append_left _ hx'⟩)
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hpl)))
    · obtain ⟨h99, ha1', hb1', -, he'⟩ := infoQ (hrel.1 t' h) hq'
      rw [hu] at hl
      simp only [QG.QLive] at hl
      by_cases hlow : (qk (k11.pt t')).2.1 ≤ C ∨ (qk (k11.pt t')).2.2 < b
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hq', ?_⟩)))
        show _ ≤ C ∨ (Cr < _ ∧ _ ≤ b - 1)
        omega
      · have hlt : (qk (k11.pt t')).2.1 < a := Classical.byContradiction fun hc =>
          hne (Equiv.trans3 he he' (Q3_le (by omega) (by omega)))
        refine Or.inr (Or.inl ⟨hq', List.mem_append_right _ ?_⟩)
        rcases e : qk (k11.pt t') with ⟨i, a', b'⟩
        rw [e] at h99 hlt hlow hl
        simp only at h99 hlt hlow hl
        subst h99
        exact mem_rectQ (by omega) (by omega) (by omega) (by omega)
  · show (if s.paths then 2 else 1) * QG.S _ (M + 1 + (s.extra ++ toks).length) - (M + 1) + 1 ≤
      (if s.paths then 2 else 1) * s.S (M + s.extra.length) - M
    rw [List.length_append, length_rectQ, hN]
    have hsplit : chain (R + 1 + Cr) 1 R = chain (R + 1 + Cr) 1 (R - b + 1) ++ chain (b - 1 + 1 + Cr) 1 (b - 1) := by
      rw [show R = (R - b + 1) + (b - 1) by omega, chain_append]
      congr 2 <;> omega
    have hq2 := Phase.quad_rows_move (R + 1 + Cr) (R - b + 1) N (a - Cr - 1) (by omega) hR (by omega) (by omega)
    have key : QG.S { s with q := .opn C Cr (b - 1), extra := s.extra ++ toks }
        (N + 1 + (a - Cr - 1) * (R - b + 1)) ≤ s.S N := by
      unfold QG.S
      rw [hu]
      simp only
      rw [hsplit]
      have := schedO_pref2 s.ps (chain (R + 1 + Cr) 1 (R - b + 1)) (chain (b - 1 + 1 + Cr) 1 (b - 1)) []
        (chain (C + 1) 1 C) N
      simp only [List.nil_append, run] at this
      refine Nat.le_trans (schedO_mono _ _ _ ?_) this
      rw [Nat.mul_comm]; exact hq2
    have := QG.le_S { s with q := .opn C Cr (b - 1), extra := s.extra ++ toks } (N + 1 + (a - Cr - 1) * (R - b + 1))
    rw [show M + 1 + (s.extra.length + (a - Cr - 1) * (R - b + 1)) = N + 1 + (a - Cr - 1) * (R - b + 1) by omega]
    split <;> omega

theorem step11_col (A : Tree → Prop) (s : QG) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel11 A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (hq : isQ (k11.pt t)) (C Cr R : Nat)
    (hu : s.q = .opn C Cr R) (hcol : (qk (k11.pt t)).2.1 ≤ C) :
    ∃ s' : QG, s'.Ok (M + 1 + s'.extra.length) ∧ Rel11 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨-, ha1, hb1, hts, he⟩ := infoQ hto hq
  generalize ha : (qk (k11.pt t)).2.1 = a at ha1 hts he hcol
  generalize hb : (qk (k11.pt t)).2.2 = b at hb1 hts he
  obtain ⟨hok1, hokq⟩ := hok
  rw [hu] at hokq
  obtain ⟨hC, hR, hC1⟩ := hokq
  generalize hN : M + s.extra.length = N at hok1 hR hC1
  let toks := rectQ a (C - a + 1) 1 (b - 1)
  refine ⟨{ s with q := .opn (a - 1) Cr (min R (b - 1)), extra := s.extra ++ toks },
    ⟨SOK.mono hok1 (by simp only [List.length_append]; omega), by simp only [List.length_append]; omega⟩,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · rcases hrel.2 t' h with hx' | ⟨hq', hx'⟩ | hp | hpl | ⟨hq', hl⟩
    · exact Or.inl (List.mem_append_left _ hx')
    · exact Or.inr (Or.inl ⟨hq', List.mem_append_left _ hx'⟩)
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hpl)))
    · obtain ⟨h99, ha1', hb1', -, he'⟩ := infoQ (hrel.1 t' h) hq'
      rw [hu] at hl
      simp only [QG.QLive] at hl
      by_cases hlow : (qk (k11.pt t')).2.1 < a ∨ ((qk (k11.pt t')).2.2 < b ∧ Cr < (qk (k11.pt t')).2.1)
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hq', ?_⟩)))
        show _ ≤ a - 1 ∨ (Cr < _ ∧ _ ≤ min R (b - 1))
        omega
      · have hlt : (qk (k11.pt t')).2.2 < b := Classical.byContradiction fun hc =>
          hne (Equiv.trans3 he he' (Q3_le (by omega) (by omega)))
        refine Or.inr (Or.inl ⟨hq', List.mem_append_right _ ?_⟩)
        rcases e : qk (k11.pt t') with ⟨i, a', b'⟩
        rw [e] at h99 hlt hlow hl ha1' hb1'
        simp only at h99 hlt hlow hl ha1' hb1'
        subst h99
        exact mem_rectQ (by omega) (by omega) (by omega) (by omega)
  · show (if s.paths then 2 else 1) * QG.S _ (M + 1 + (s.extra ++ toks).length) - (M + 1) + 1 ≤
      (if s.paths then 2 else 1) * s.S (M + s.extra.length) - M
    rw [List.length_append, length_rectQ, hN]
    have hsR : chain (R + 1 + Cr) 1 R =
        chain (R + 1 + Cr) 1 (R - min R (b - 1)) ++ chain (min R (b - 1) + 1 + Cr) 1 (min R (b - 1)) := by
      rw [show R = (R - min R (b - 1)) + min R (b - 1) by omega, chain_append]
      congr 2 <;> omega
    have hsC : chain (C + 1) 1 C = chain (C + 1) 1 (C - a + 1) ++ chain (a - 1 + 1) 1 (a - 1) := by
      rw [show C = (C - a + 1) + (a - 1) by omega, chain_append]
      congr 2 <;> omega
    have hq2 := Phase.quad_rows_move (C + 1) (C - a + 1) N (b - 1) (by omega) (by omega) (by omega) (by omega)
    have key : QG.S { s with q := .opn (a - 1) Cr (min R (b - 1)), extra := s.extra ++ toks }
        (N + 1 + (C - a + 1) * (b - 1)) ≤ s.S N := by
      unfold QG.S
      rw [hu]
      simp only
      rw [hsR, hsC]
      refine Nat.le_trans (schedO_mono _ _ _ ?_) (schedO_pref2 _ _ _ _ _ N)
      have := run_mono (chain (C + 1) 1 (C - a + 1)) (le_run (chain (R + 1 + Cr) 1 (R - min R (b - 1))) N)
      omega
    have := QG.le_S { s with q := .opn (a - 1) Cr (min R (b - 1)), extra := s.extra ++ toks } (N + 1 + (C - a + 1) * (b - 1))
    rw [show M + 1 + (s.extra.length + (C - a + 1) * (b - 1)) = N + 1 + (C - a + 1) * (b - 1) by omega]
    split <;> omega

theorem schedR_nil (Z : Nat) : schedR [] [] [] Z = Z := by rw [schedR]; simp

theorem schedR_run (L R C : List Nat) (Z : Nat) : run (L ++ R ++ C) Z ≤ schedR L R C Z := by
  have h1 := schedR_prefL L [] R C Z
  have h2 := schedR_prefR [] R [] C (run L Z)
  have h3 := schedR_prefC [] [] C [] (run R (run L Z))
  simp only [List.append_nil] at h1 h2 h3
  rw [schedR_nil] at h3
  rw [run_append, run_append]
  omega

def qSurv (q : QS) (v : Nat) : List Pt :=
  match q with
  | .unop => cutQ 99 v
  | .opn C Cr R => cutColsQ 99 v C ++ cutRowsQ 99 v Cr R

theorem step11_path (A : Tree → Prop) (s : QG) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel11 A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (hp : s.paths = true)
    (h0 : (k11.pt t).1 = 0) :
    ∃ s' : QG, s'.Ok (M + 1 + s'.extra.length) ∧ Rel11 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨hv1, he, hvs, -⟩ := info11_path hto h0
  generalize hv : (k11.pt t).2.1 = v at hv1 he hvs
  have hvM : v ≤ M := by omega
  obtain ⟨hok1, hokq⟩ := hok
  let ex := s.extra ++ cutRay 0 v ++ tokRows 1 (v - 1) 1 (nP (v - 1) s.r1) ++ qSurv s.q v
  refine ⟨⟨some 0, .opn 0 0 0, false, ex⟩, ⟨by simp only [SOK]; omega, by simp only; omega⟩,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · have ht' := hrel.1 t' h
    rcases hrel.2 t' h with hx | ⟨hq, hx⟩ | ⟨-, h0'⟩ | ⟨h1', hal⟩ | ⟨hq, hl⟩
    · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
    · exact Or.inr (Or.inl ⟨hq, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))⟩)
    · obtain ⟨hv1', he', -, hb0⟩ := info11_path ht' h0'
      have hlt : (k11.pt t').2.1 < v := Classical.byContradiction fun hc =>
        hne (Emb.trans he.1 (Emb.trans (emb_pth (by omega)) he'.2.1))
      refine Or.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
      rcases e : k11.pt t' with ⟨i', a', b'⟩
      rw [e] at h0' hv1' hlt hb0
      exact mem_cutRay.mpr ⟨h0', hv1', hlt, hb0⟩
    · obtain ⟨hb1, hba, -, he'⟩ := info11_plane ht' h1'
      have hlt : (k11.pt t').2.1 + 1 < v := Classical.byContradiction fun hc =>
        hne (Emb.trans he.1 (Emb.trans (pth_le_V1 (by omega) (by omega)) he'.2.1))
      refine Or.inl (List.mem_append_left _ (List.mem_append_right _ ?_))
      rcases e : k11.pt t' with ⟨k', a', b'⟩
      rw [e] at h1' hal hb1 hba hlt
      simp only at h1' hal hb1 hba hlt
      subst h1'
      rw [mem_tokRows]
      cases er : s.r1 with
      | none => simp only [nP]; exact ⟨trivial, by omega, by omega, hba, by omega⟩
      | some r =>
        rw [er] at hal; simp only [MS.alive] at hal
        simp only [nP]; exact ⟨trivial, by omega, by omega, hba, by omega⟩
    · obtain ⟨h99, ha1, hb1, -, he'⟩ := infoQ ht' hq
      have hlt : (qk (k11.pt t')).2.1 + (qk (k11.pt t')).2.2 + 1 ≤ v := Classical.byContradiction fun hc =>
        hne (Emb.trans he.1 (Emb.trans (pth_le_Q3 (by omega) ha1 hb1) he'.2.1))
      refine Or.inr (Or.inl ⟨hq, List.mem_append_right _ ?_⟩)
      rcases e : qk (k11.pt t') with ⟨i, a', b'⟩
      rw [e] at h99 ha1 hb1 hlt hl
      simp only at h99 ha1 hb1 hlt hl
      subst h99
      unfold qSurv
      cases hqs : s.q with
      | unop => exact mem_cutQ.mpr ⟨rfl, ha1, hb1, hlt⟩
      | opn C Cr R =>
        rw [hqs] at hl
        simp only [QG.QLive] at hl
        rcases hl with hl | ⟨hl1, hl2⟩
        · exact List.mem_append_left _ (mem_cutColsQ.mpr ⟨rfl, ha1, hl, hb1, hlt⟩)
        · exact List.mem_append_right _ (mem_cutRowsQ.mpr ⟨rfl, hl1, hb1, hl2, hlt⟩)
  · generalize hN : M + s.extra.length = N at hok1 hokq
    have hvN : v ≤ N := by omega
    have s1 := surv_plane 1 v N s.r1 (by decide) (by omega) hvN hok1
    -- the plane's rows at `N`
    have hL : ∀ p : PSt, (p = .full ∧ s.r1 = none) ∨ (p = .rows (rows 1 s.r1 0) ∧ s.r1 ≠ none) →
        ∀ R C : List Nat, ∀ Z, N ≤ Z → run (rows 1 s.r1 Z ++ R ++ C) Z ≤ schedO p R C Z := by
      intro p hp R C Z hZ
      rcases hp with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
      · show _ ≤ schedF R C Z
        rw [hr]
        exact Nat.le_trans (schedR_run _ R C Z) (schedF_enter R C Z)
      · show _ ≤ schedR _ R C Z
        have : rows 1 s.r1 Z = rows 1 s.r1 0 := by
          cases e : s.r1 with
          | none => exact absurd e hr
          | some r => rfl
        rw [this]; exact schedR_run _ R C Z
    have hps : (s.ps = .full ∧ s.r1 = none) ∨ (s.ps = .rows (rows 1 s.r1 0) ∧ s.r1 ≠ none) := by
      unfold QG.ps; cases s.r1 <;> simp
    have hgain : (tokRows 1 (v - 1) 1 (nP (v - 1) s.r1)).length + (qSurv s.q v).length ≤ 2 * (s.S N - N) := by
      rw [length_tokRows]
      unfold QG.S qSurv
      cases hqs : s.q with
      | unop =>
        dsimp only
        have hmem : (1, N - 2) ∈ openPairs 1 N := mem_openPairs.mpr ⟨Nat.le_refl _, by omega, by omega⟩
        have ho := schedU_open s.ps N 1 (N - 2) hmem
        have hr := hL s.ps hps (qRows 1 1 (N - 2)) (qCols 1 1) (N + 1) (by omega)
        have eC : qCols 1 1 = [] := rfl
        have eR : qRows 1 1 (N - 2) = chain (N - 2) 1 (N - 3) := by
          unfold qRows; congr 1 <;> omega
        rw [eC, eR, List.append_nil] at hr
        rw [eC, eR] at ho
        have hga := run_append_gain (rows 1 s.r1 (N + 1)) (chain (N - 2) 1 (N - 3)) (N + 1)
        have hgm := gain_rows_mono 1 s.r1 (show N ≤ N + 1 by omega)
        have hcg := chain_gain_ge (N - 3) (N - 2) (N + 1) (by omega) (by omega)
        rw [show N + 1 - (N - 2) + (N - 3) - 1 = N - 1 by omega] at hcg
        have hq := length_cutQ 99 v
        have hm1 : tsum (v - 2) (v - 2) ≤ tsum (N - 2) (N - 2) :=
          Nat.le_trans (tsum_mono (by omega) _) (Phase.tsum_mono_n _ (by omega))
        have hm2 : tsum (N - 2) (N - 2) ≤ tsum (N - 1) (N - 3) + 2 := by
          have h1 := tsum_mono (show N - 2 ≤ N - 1 by omega) (N - 2)
          have h2 : tsum (N - 1) (N - 2) = tsum (N - 1) (N - 3) + ((N - 1) - (N - 3)) := by
            rw [show N - 2 = (N - 3) + 1 by omega]; rfl
          omega
        simp only [Phase.gain] at hga hcg
        have := le_run (rows 1 s.r1 (N + 1)) (N + 1)
        have := le_run (rows 1 s.r1 (N + 1) ++ chain (N - 2) 1 (N - 3)) (N + 1)
        omega
      | opn C Cr R =>
        dsimp only
        rw [hqs] at hokq
        obtain ⟨hC, hR, hC1⟩ := hokq
        have hr := hL s.ps hps (chain (R + 1 + Cr) 1 R) (chain (C + 1) 1 C) N (Nat.le_refl _)
        have hga1 := run_append_gain (rows 1 s.r1 N ++ chain (R + 1 + Cr) 1 R) (chain (C + 1) 1 C) N
        have hga2 := run_append_gain (rows 1 s.r1 N) (chain (R + 1 + Cr) 1 R) N
        have hcR := chain_gain_ge R (R + 1 + Cr) N hR (by omega)
        have hcC := chain_gain_ge C (C + 1) N hC1 (by omega)
        rw [show N - (R + 1 + Cr) + R - 1 = N - 2 - Cr by omega] at hcR
        rw [show N - (C + 1) + C - 1 = N - 2 by omega] at hcC
        have l1 := length_cutColsQ 99 v C
        have l2 := length_cutRowsQ 99 v Cr R
        have m1 := tsum_mono (show v - 2 ≤ N - 2 by omega) C
        have m2 := tsum_mono (show v - 2 - Cr ≤ N - 2 - Cr by omega) R
        simp only [Phase.gain] at hga1 hga2 hcR hcC
        rw [List.length_append]
        have : schedO s.ps (chain (R + 1 + Cr) 1 R) (chain (C + 1) 1 C) N =
            schedO s.ps (chain (R + 1 + Cr) 1 R) (chain (C + 1) 1 C) N := rfl
        omega
    have e1 : QG.phi ⟨some 0, .opn 0 0 0, false, ex⟩ (M + 1) =
        s.extra.length + (v - 1) + (tokRows 1 (v - 1) 1 (nP (v - 1) s.r1)).length + (qSurv s.q v).length := by
      have hS : ∀ Z, QG.S ⟨some 0, .opn 0 0 0, false, ex⟩ Z = Z := fun Z => by
        show schedR _ _ _ Z = Z
        exact schedR_nil Z
      simp only [QG.phi, hS, Bool.false_eq_true, ite_false, Nat.one_mul, ex, List.length_append, length_cutRay]
      omega
    have e2 : s.phi M = 2 * s.S N - M := by simp [QG.phi, hp, hN]
    rw [e1, e2]
    have := s.le_S N
    omega

theorem step11 (A : Tree → Prop) (s : QG) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel11 A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) :
    ∃ s' : QG, s'.Ok (M + 1 + s'.extra.length) ∧ Rel11 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  rcases hrel.2 t ht with hx | ⟨hq, hx⟩ | ⟨hp, h0⟩ | ⟨h1, hal⟩ | ⟨hq, hl⟩
  · refine step11_tok A s M hok hrel t ht _ hx fun t' h hne => ⟨fun e => hne ?_, fun hq' e => ?_⟩
    · exact k11.ord t t' hto (hrel.1 t' h) (by rw [e]) (by rw [e]; exact ptle_refl _ _)
    · have := (infoQ (hrel.1 t' h) hq').1; rw [e] at this; exact pt_le7 hto |> fun h7 => by omega
  · refine step11_tok A s M hok hrel t ht _ hx fun t' h hne => ⟨fun e => ?_, fun hq' e => hne ?_⟩
    · have h7 := pt_le7 (hrel.1 t' h); have := (infoQ hto hq).1; rw [← e] at this; omega
    · obtain ⟨-, -, -, -, he⟩ := infoQ hto hq
      obtain ⟨-, -, -, -, he'⟩ := infoQ (hrel.1 t' h) hq'
      rw [e] at he'
      exact Equiv.trans3 he he' (Emb.refl _)
  · exact step11_path A s M hM hok hrel t ht hsz hp h0
  · exact step11_plane A s M hM hok hrel t ht hsz h1 hal
  · cases hqs : s.q with
    | unop => exact step11_open A s M hM hok hrel t ht hsz hq hqs
    | opn C Cr R =>
      rw [hqs] at hl
      simp only [QG.QLive] at hl
      rcases hl with hl | hl
      · exact step11_col A s M hM hok hrel t ht hsz hq C Cr R hqs hl
      · exact step11_row A s M hM hok hrel t ht hsz hq C Cr R hqs hl

def init11 : QG := ⟨none, .unop, true, []⟩

theorem init11_val : init11.phi 7 ≤ restBound := by native_decide

theorem bound11 (seq : List Tree) (h : Continues o11 seq) : seq.length - 3 ≤ restBound := by
  refine Nat.le_trans ?_ init11_val
  suffices key : ∀ n k (s : QG), seq.length - k = n → 3 ≤ k → s.Ok (k + 4 + s.extra.length) →
      Rel11 (AliveAt o11 seq k) s → seq.length - k ≤ s.phi (k + 4) by
    refine key _ 3 _ rfl (Nat.le_refl _) ⟨trivial, trivial⟩ ⟨fun t ht => ht.1, fun t ht => ?_⟩
    rcases info11 ht.1 with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨h2, h6, -⟩ | ⟨h7, -⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h0⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, trivial⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨h2, by omega⟩, trivial⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, trivial⟩)))
  intro n
  induction n with
  | zero => intro k s hn _ _ _; omega
  | succ n ih =>
    intro k s hn hk hok hrel
    have hks : k < seq.length := by omega
    have hA : AliveAt o11 seq k seq[k] :=
      ⟨fun x hx => h.2.2 x hx k hks hk, fun j hj h3 hjk => h.2.1 j k hjk hks h3⟩
    have hsz : seq[k].size ≤ k + 4 := h.1 k hks hk
    obtain ⟨s', hok', hrel', hphi⟩ := step11 (AliveAt o11 seq k) s (k + 4) (by omega) hok hrel seq[k] hA hsz
    have hrel'' : Rel11 (AliveAt o11 seq (k + 1)) s' :=
      ⟨fun t ht => ht.1, fun t ht => hrel'.2 t ⟨⟨ht.1, fun j hj h3 hjk => ht.2 j hj h3 (by omega)⟩,
        ht.2 k hks hk (by omega)⟩⟩
    have e : k + 4 + 1 = k + 1 + 4 := by omega
    rw [e] at hphi hok'
    have := ih (k + 1) s' (by omega) (by omega) hok' hrel''
    omega
