import TreeCert.SchedYC

/-!
# The two-quadrant game (openings #0, #1, #3)

A model gives the paths (index 0), the quadrant `Y` (index 1, coordinates `yq`, size `a + b + 1`) and
the quadrant `C` (index 2, coordinates `cq`, size `u + w + 3`), with `Y(a, b) ≤ C(u, w)` whenever
`a ≤ u` and `b ≤ w + 1`. Tokens are keyed: a path by its point, `Y` trees by `(99, a, b)`, `C` trees
by `(98, u, w)`.
-/

open Tree Phase MP

structure YCM (o : List Tree) where
  m : Model o
  yq : Pt → Nat × Nat
  cq : Pt → Nat × Nat
  info : ∀ t, Alive o t →
    ((m.pt t).1 = 0 ∧ 1 ≤ (m.pt t).2.1 ∧ t.size = (m.pt t).2.1 ∧ (m.pt t).2.2 = 0) ∨
    ((m.pt t).1 = 1 ∧ 1 ≤ (yq (m.pt t)).1 ∧ 1 ≤ (yq (m.pt t)).2 ∧
      t.size = (yq (m.pt t)).1 + (yq (m.pt t)).2 + 1) ∨
    ((m.pt t).1 = 2 ∧ 1 ≤ (cq (m.pt t)).1 ∧ 1 ≤ (cq (m.pt t)).2 ∧
      t.size = (cq (m.pt t)).1 + (cq (m.pt t)).2 + 3)
  yord : ∀ t t', Alive o t → Alive o t' → (m.pt t).1 = 1 → (m.pt t').1 = 1 →
    (yq (m.pt t)).1 ≤ (yq (m.pt t')).1 → (yq (m.pt t)).2 ≤ (yq (m.pt t')).2 → Emb t t'
  cord : ∀ t t', Alive o t → Alive o t' → (m.pt t).1 = 2 → (m.pt t').1 = 2 →
    (cq (m.pt t)).1 ≤ (cq (m.pt t')).1 → (cq (m.pt t)).2 ≤ (cq (m.pt t')).2 → Emb t t'
  cut : ∀ t t', Alive o t → Alive o t' → (m.pt t).1 = 1 → (m.pt t').1 = 2 →
    (yq (m.pt t)).1 ≤ (cq (m.pt t')).1 → (yq (m.pt t)).2 ≤ (cq (m.pt t')).2 + 1 → Emb t t'
  pY : ∀ t t', Alive o t → Alive o t' → (m.pt t).1 = 0 → (m.pt t').1 = 1 →
    (m.pt t).2.1 ≤ (yq (m.pt t')).1 + (yq (m.pt t')).2 → Emb t t'
  pC : ∀ t t', Alive o t → Alive o t' → (m.pt t).1 = 0 → (m.pt t').1 = 2 →
    (m.pt t).2.1 ≤ (cq (m.pt t')).1 + (cq (m.pt t')).2 + 1 → Emb t t'
  pp : ∀ t t', Alive o t → Alive o t' → (m.pt t).1 = 0 → (m.pt t').1 = 0 →
    (m.pt t).2.1 ≤ (m.pt t').2.1 → Emb t t'

variable {o : List Tree}

def YCM.key (pm : YCM o) (t : Tree) : Pt :=
  if (pm.m.pt t).1 = 1 then (99, (pm.yq (pm.m.pt t)).1, (pm.yq (pm.m.pt t)).2)
  else if (pm.m.pt t).1 = 2 then (98, (pm.cq (pm.m.pt t)).1, (pm.cq (pm.m.pt t)).2)
  else pm.m.pt t

def QLiveN (q : QN) (sx : Nat × Nat) : Prop :=
  match q with
  | .unop => True
  | .opn C Cr R => sx.1 ≤ C ∨ (Cr < sx.1 ∧ sx.2 ≤ R)

def QOk (q : QN) (off N : Nat) : Prop :=
  match q with
  | .unop => True
  | .opn C Cr R => C ≤ Cr ∧ R + off + Cr + 1 ≤ N ∧ C + off + 1 ≤ N

structure YS where
  Cs : QN
  Ys : QN
  paths : Bool
  extra : List Pt

namespace YS

def phi (s : YS) (M : Nat) : Nat := (if s.paths then 2 else 1) * bestYC s.Cs s.Ys (M + s.extra.length) - M

def Live (pm : YCM o) (s : YS) (t : Tree) : Prop :=
  pm.key t ∈ s.extra ∨ (s.paths = true ∧ (pm.m.pt t).1 = 0) ∨
    ((pm.m.pt t).1 = 1 ∧ QLiveN s.Ys (pm.yq (pm.m.pt t))) ∨ ((pm.m.pt t).1 = 2 ∧ QLiveN s.Cs (pm.cq (pm.m.pt t)))

def Ok (s : YS) (N : Nat) : Prop := QOk s.Ys 1 N ∧ QOk s.Cs 3 N

end YS

def RelY (pm : YCM o) (A : Tree → Prop) (s : YS) : Prop :=
  (∀ t, A t → Alive o t) ∧ ∀ t, A t → s.Live pm t

theorem QOk.mono {q : QN} {off N N' : Nat} (h : QOk q off N) (hN : N ≤ N') : QOk q off N' := by
  cases q with
  | unop => trivial
  | opn C Cr R => simp only [QOk] at h ⊢; omega

theorem YCM.key_eq (pm : YCM o) {t t' : Tree} (ht : Alive o t) (ht' : Alive o t') (h : pm.key t = pm.key t') :
    Emb t t' := by
  unfold YCM.key at h
  rcases pm.info t ht with ⟨a0, -⟩ | ⟨a1, -⟩ | ⟨a2, -⟩ <;>
    rcases pm.info t' ht' with ⟨b0, -⟩ | ⟨b1, -⟩ | ⟨b2, -⟩
  · simp only [a0, b0, show (0:Nat) ≠ 1 by decide, show (0:Nat) ≠ 2 by decide, ite_false] at h
    exact pm.m.ord t t' ht ht' (by rw [h]) (by rw [h]; exact ptle_refl _ _)
  · simp only [a0, b1, show (0:Nat) ≠ 1 by decide, show (0:Nat) ≠ 2 by decide, ite_false, ite_true] at h
    have := congrArg Prod.fst h; simp only at this; omega
  · simp only [a0, b2, show (0:Nat) ≠ 1 by decide, show (0:Nat) ≠ 2 by decide, show (2:Nat) ≠ 1 by decide,
      ite_false, ite_true] at h
    have := congrArg Prod.fst h; simp only at this; omega
  · simp only [a1, b0, show (0:Nat) ≠ 1 by decide, show (0:Nat) ≠ 2 by decide, ite_false, ite_true] at h
    have := congrArg Prod.fst h; simp only at this; omega
  · simp only [a1, b1, ite_true] at h
    have e1 := congrArg (·.2.1) h; have e2 := congrArg (·.2.2) h
    simp only at e1 e2
    exact pm.yord t t' ht ht' a1 b1 (by omega) (by omega)
  · simp only [a1, b2, show (2:Nat) ≠ 1 by decide, ite_false, ite_true] at h
    have := congrArg Prod.fst h; simp only at this; omega
  · simp only [a2, b0, show (0:Nat) ≠ 1 by decide, show (0:Nat) ≠ 2 by decide, show (2:Nat) ≠ 1 by decide,
      ite_false, ite_true] at h
    have := congrArg Prod.fst h; simp only at this; omega
  · simp only [a2, b1, show (2:Nat) ≠ 1 by decide, ite_false, ite_true] at h
    have := congrArg Prod.fst h; simp only at this; omega
  · simp only [a2, b2, show (2:Nat) ≠ 1 by decide, ite_false, ite_true] at h
    have e1 := congrArg (·.2.1) h; have e2 := congrArg (·.2.2) h
    simp only at e1 e2
    exact pm.cord t t' ht ht' a2 b2 (by omega) (by omega)

theorem stepY_tok (pm : YCM o) (A : Tree → Prop) (s : YS) (M : Nat) (hok : s.Ok (M + s.extra.length))
    (hrel : RelY pm A s) (t : Tree) (ht : A t) (hx : pm.key t ∈ s.extra) :
    ∃ s' : YS, s'.Ok (M + 1 + s'.extra.length) ∧ RelY pm (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hlen := List.length_erase_of_mem hx
  have hpos : 0 < s.extra.length := List.length_pos_of_mem hx
  have eN : M + 1 + (s.extra.erase (pm.key t)).length = M + s.extra.length := by omega
  refine ⟨{ s with extra := s.extra.erase (pm.key t) }, ?_, ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · show YS.Ok _ (M + 1 + (s.extra.erase (pm.key t)).length)
    rw [eN]; exact hok
  · rcases hrel.2 t' h with hx' | hr
    · left
      show pm.key t' ∈ s.extra.erase (pm.key t)
      by_cases he : pm.key t' = pm.key t
      · exact absurd (pm.key_eq (hrel.1 t ht) (hrel.1 t' h) he.symm) hne
      · exact (List.mem_erase_of_ne he).mpr hx'
    · exact Or.inr hr
  · show (if s.paths then 2 else 1) * bestYC s.Cs s.Ys (M + 1 + (s.extra.erase (pm.key t)).length) - (M + 1) + 1 ≤
      (if s.paths then 2 else 1) * bestYC s.Cs s.Ys (M + s.extra.length) - M
    rw [eN]
    have := le_bestYC s.Cs s.Ys (M + s.extra.length)
    split <;> omega

def rectK (k s1 n x1 m : Nat) : List Pt :=
  (List.range n).flatMap fun i => (List.range m).map fun j => (k, s1 + i, x1 + j)

theorem length_rectK (k s1 n x1 m : Nat) : (rectK k s1 n x1 m).length = n * m := by
  unfold rectK
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [Nat.succ_mul]

theorem mem_rectK {k s1 n x1 m s x : Nat} (h1 : s1 ≤ s) (h2 : s < s1 + n) (h3 : x1 ≤ x) (h4 : x < x1 + m) :
    (k, s, x) ∈ rectK k s1 n x1 m := by
  unfold rectK
  exact List.mem_flatMap.mpr ⟨s - s1, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨x - x1, List.mem_range.mpr (by omega), by
      simp only [Prod.mk.injEq]; exact ⟨trivial, by omega, by omega⟩⟩⟩

theorem YCM.key_Y (pm : YCM o) {t : Tree} (h1 : (pm.m.pt t).1 = 1) :
    pm.key t = (99, (pm.yq (pm.m.pt t)).1, (pm.yq (pm.m.pt t)).2) := by
  unfold YCM.key; simp [h1]

theorem YCM.key_C (pm : YCM o) {t : Tree} (h2 : (pm.m.pt t).1 = 2) :
    pm.key t = (98, (pm.cq (pm.m.pt t)).1, (pm.cq (pm.m.pt t)).2) := by
  unfold YCM.key; simp [h2]

theorem YCM.infoY (pm : YCM o) {t : Tree} (ht : Alive o t) (h1 : (pm.m.pt t).1 = 1) :
    1 ≤ (pm.yq (pm.m.pt t)).1 ∧ 1 ≤ (pm.yq (pm.m.pt t)).2 ∧
      t.size = (pm.yq (pm.m.pt t)).1 + (pm.yq (pm.m.pt t)).2 + 1 := by
  rcases pm.info t ht with h | h | h
  · omega
  · exact h.2
  · omega

theorem YCM.infoC (pm : YCM o) {t : Tree} (ht : Alive o t) (h2 : (pm.m.pt t).1 = 2) :
    1 ≤ (pm.cq (pm.m.pt t)).1 ∧ 1 ≤ (pm.cq (pm.m.pt t)).2 ∧
      t.size = (pm.cq (pm.m.pt t)).1 + (pm.cq (pm.m.pt t)).2 + 3 := by
  rcases pm.info t ht with h | h | h
  · omega
  · omega
  · exact h.2

theorem YCM.infoP (pm : YCM o) {t : Tree} (ht : Alive o t) (h0 : (pm.m.pt t).1 = 0) :
    1 ≤ (pm.m.pt t).2.1 ∧ t.size = (pm.m.pt t).2.1 ∧ (pm.m.pt t).2.2 = 0 := by
  rcases pm.info t ht with h | h | h
  · exact h.2
  · omega
  · omega

def cutToks (Cs : QN) (a x0 : Nat) : List Pt :=
  match Cs with
  | .unop => []
  | .opn Cc Cr R => rectK 98 a (Cc + 1 - a) 1 (x0 - 1) ++ rectK 98 (Cr + 1) (a - 1 - Cr) x0 (R + 1 - x0)

theorem length_cutToks (Cs : QN) (a x0 : Nat) : (cutToks Cs a x0).length = (cutC Cs a x0).2 := by
  cases Cs with
  | unop => rfl
  | opn Cc Cr R => simp only [cutToks, cutC, List.length_append, length_rectK]; rw [Nat.mul_comm (a - 1 - Cr)]

theorem stepY_open (pm : YCM o) (A : Tree → Prop) (s : YS) (M : Nat) (hok : s.Ok (M + s.extra.length))
    (hrel : RelY pm A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (h1 : (pm.m.pt t).1 = 1) (hu : s.Ys = .unop) :
    ∃ s' : YS, s'.Ok (M + 1 + s'.extra.length) ∧ RelY pm (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨ha1, hb1, hts⟩ := pm.infoY hto h1
  generalize ha : (pm.yq (pm.m.pt t)).1 = a at ha1 hts
  generalize hb : (pm.yq (pm.m.pt t)).2 = b at hb1 hts
  obtain ⟨-, hokC⟩ := hok
  generalize hN : M + s.extra.length = N at hokC
  refine ⟨⟨(cutC s.Cs a (b - 1)).1, .opn (a - 1) (a - 1) (b - 1), s.paths, s.extra ++ cutToks s.Cs a (b - 1)⟩,
    ⟨?_, ?_⟩, ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · simp only [QOk, List.length_append]; omega
  · cases hc : s.Cs with
    | unop => simp only [cutC, QOk, List.length_append]; omega
    | opn Cc Cr R =>
      rw [hc] at hokC; simp only [QOk] at hokC
      simp only [cutC, QOk, List.length_append]; omega
  · have ht' := hrel.1 t' h
    rcases hrel.2 t' h with hx | hp | ⟨h1', hl⟩ | ⟨h2', hl⟩
    · exact Or.inl (List.mem_append_left _ hx)
    · exact Or.inr (Or.inl hp)
    · refine Or.inr (Or.inr (Or.inl ⟨h1', ?_⟩))
      show _ ≤ a - 1 ∨ (a - 1 < _ ∧ _ ≤ b - 1)
      by_cases c1 : (pm.yq (pm.m.pt t')).1 ≤ a - 1
      · exact Or.inl c1
      · by_cases c2 : (pm.yq (pm.m.pt t')).2 ≤ b - 1
        · exact Or.inr ⟨by omega, c2⟩
        · exact absurd (pm.yord t t' hto ht' h1 h1' (by omega) (by omega)) hne
    · obtain ⟨hu1, hw1, -⟩ := pm.infoC ht' h2'
      have hcut : ¬ (a ≤ (pm.cq (pm.m.pt t')).1 ∧ b ≤ (pm.cq (pm.m.pt t')).2 + 1) := fun ⟨c1, c2⟩ =>
        hne (pm.cut t t' hto ht' h1 h2' (by omega) (by omega))
      generalize hu' : (pm.cq (pm.m.pt t')).1 = u at hu1 hcut hl
      generalize hw' : (pm.cq (pm.m.pt t')).2 = w at hw1 hcut hl
      cases hc : s.Cs with
      | unop =>
        refine Or.inr (Or.inr (Or.inr ⟨h2', ?_⟩))
        simp only [cutC, QLiveN]; rw [hu', hw']; omega
      | opn Cc Cr R =>
        rw [hc] at hl; simp only [QLiveN] at hl
        by_cases hlive : u ≤ min Cc (a - 1) ∨ (Cr < u ∧ w ≤ min R (b - 1 - 1))
        · refine Or.inr (Or.inr (Or.inr ⟨h2', ?_⟩))
          simp only [cutC, QLiveN]; rw [hu', hw']; exact hlive
        · refine Or.inl (List.mem_append_right _ ?_)
          rw [pm.key_C h2', hu', hw']
          simp only [cutToks]
          rcases hl with hl | ⟨hl1, hl2⟩
          · exact List.mem_append_left _ (mem_rectK (by omega) (by omega) (by omega) (by omega))
          · by_cases hu2 : u ≤ Cc
            · exact List.mem_append_left _ (mem_rectK (by omega) (by omega) (by omega) (by omega))
            · exact List.mem_append_right _ (mem_rectK (by omega) (by omega) (by omega) (by omega))
  · show (if s.paths then 2 else 1) * bestYC _ _ (M + 1 + (s.extra ++ cutToks s.Cs a (b - 1)).length) - (M + 1) + 1 ≤
      (if s.paths then 2 else 1) * bestYC s.Cs s.Ys (M + s.extra.length) - M
    dsimp only
    rw [List.length_append, length_cutToks, hN, hu]
    have hmem : (a, b) ∈ openPairs 1 N := mem_openPairs.mpr ⟨ha1, hb1, by omega⟩
    have key := bestYC_Yopen s.Cs N a b hmem
    rw [show M + 1 + (s.extra.length + (cutC s.Cs a (b - 1)).2) = N + 1 + (cutC s.Cs a (b - 1)).2 by omega]
    have := le_bestYC (cutC s.Cs a (b - 1)).1 (.opn (a - 1) (a - 1) (b - 1)) (N + 1 + (cutC s.Cs a (b - 1)).2)
    split <;> omega

theorem stepC_open (pm : YCM o) (A : Tree → Prop) (s : YS) (M : Nat) (hok : s.Ok (M + s.extra.length))
    (hrel : RelY pm A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (h2 : (pm.m.pt t).1 = 2) (hu : s.Cs = .unop) :
    ∃ s' : YS, s'.Ok (M + 1 + s'.extra.length) ∧ RelY pm (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨ha1, hb1, hts⟩ := pm.infoC hto h2
  generalize ha : (pm.cq (pm.m.pt t)).1 = a at ha1 hts
  generalize hb : (pm.cq (pm.m.pt t)).2 = b at hb1 hts
  obtain ⟨hokY, -⟩ := hok
  generalize hN : M + s.extra.length = N at hokY
  refine ⟨⟨.opn (a - 1) (a - 1) (b - 1), s.Ys, s.paths, s.extra⟩,
    ⟨QOk.mono hokY (show N ≤ M + 1 + s.extra.length by omega),
      show a - 1 ≤ a - 1 ∧ b - 1 + 3 + (a - 1) + 1 ≤ M + 1 + s.extra.length ∧ a - 1 + 3 + 1 ≤ M + 1 + s.extra.length by omega⟩,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · have ht' := hrel.1 t' h
    rcases hrel.2 t' h with hx | hp | hy | ⟨h2', hl⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hy))
    · refine Or.inr (Or.inr (Or.inr ⟨h2', ?_⟩))
      show _ ≤ a - 1 ∨ (a - 1 < _ ∧ _ ≤ b - 1)
      by_cases c1 : (pm.cq (pm.m.pt t')).1 ≤ a - 1
      · exact Or.inl c1
      · by_cases c2 : (pm.cq (pm.m.pt t')).2 ≤ b - 1
        · exact Or.inr ⟨by omega, c2⟩
        · exact absurd (pm.cord t t' hto ht' h2 h2' (by omega) (by omega)) hne
  · show (if s.paths then 2 else 1) * bestYC _ _ (M + 1 + s.extra.length) - (M + 1) + 1 ≤
      (if s.paths then 2 else 1) * bestYC s.Cs s.Ys (M + s.extra.length) - M
    dsimp only
    rw [hN, hu, show M + 1 + s.extra.length = N + 1 by omega]
    have key := bestYC_Copen s.Ys N a b (mem_openPairs.mpr ⟨ha1, hb1, by omega⟩)
    have := le_bestYC (.opn (a - 1) (a - 1) (b - 1)) s.Ys (N + 1)
    split <;> omega

/-- A move in an opened quadrant with offset `off`, at `(a, b)`: the new state and its tokens. -/
def qMove (k _off : Nat) (q : QN) (a b : Nat) : QN × List Pt :=
  match q with
  | .unop => (.unop, [])
  | .opn C Cr R =>
    if a ≤ C then (.opn (a - 1) Cr (min R (b - 1)), rectK k a (C - a + 1) 1 (b - 1))
    else (.opn C Cr (b - 1), rectK k (Cr + 1) (a - Cr - 1) b (R - b + 1))

theorem qMove_cover (k off : Nat) (C Cr R a b u w : Nat) (hC : C ≤ Cr) (hlive : QLiveN (.opn C Cr R) (a, b))
    (hl : QLiveN (.opn C Cr R) (u, w)) (_hu1 : 1 ≤ u) (hw1 : 1 ≤ w) (hk : ¬ (a ≤ u ∧ b ≤ w)) :
    QLiveN (qMove k off (.opn C Cr R) a b).1 (u, w) ∨ (k, u, w) ∈ (qMove k off (.opn C Cr R) a b).2 := by
  simp only [QLiveN] at hlive hl
  simp only [qMove]
  split
  · simp only [QLiveN]
    by_cases c : u < a ∨ (w < b ∧ Cr < u)
    · left; omega
    · right; exact mem_rectK (by omega) (by omega) (by omega) (by omega)
  · simp only [QLiveN]
    by_cases c : u ≤ C ∨ w < b
    · left; omega
    · right; exact mem_rectK (by omega) (by omega) (by omega) (by omega)

/-- The removed chains pay for a move in an opened quadrant (as a statement about `bestYC`). -/
theorem qMove_pay_C (Ys : QN) (C Cr R a b N : Nat) (hC : C ≤ Cr) (hR : R + 3 + Cr ≤ N) (hC1 : C + 3 ≤ N)
    (hlive : QLiveN (.opn C Cr R) (a, b)) (ha : 1 ≤ a) (hb : 1 ≤ b) (hsz : a + b + 3 ≤ N) :
    bestYC (qMove 98 3 (.opn C Cr R) a b).1 Ys (N + 1 + (qMove 98 3 (.opn C Cr R) a b).2.length) ≤
      bestYC (.opn C Cr R) Ys N := by
  simp only [QLiveN] at hlive
  simp only [qMove]
  split
  · rw [length_rectK]
    have h1 := bestYC_Crows Ys C Cr (R - min R (b - 1)) R N (by omega)
    have h2 := bestYC_Ccols Ys Cr (R - (R - min R (b - 1))) (C - a + 1) C
      (run (chain (R + 3 + Cr) 1 (R - min R (b - 1))) N) (by omega)
    rw [show R - (R - min R (b - 1)) = min R (b - 1) by omega, show C - (C - a + 1) = a - 1 by omega] at h2
    rw [show R - (R - min R (b - 1)) = min R (b - 1) by omega] at h1
    have hq := Phase.quad_rows_move (C + 3) (C - a + 1) N (b - 1) (by omega) hC1 (by omega) (by omega)
    have hm := run_mono (chain (C + 3) 1 (C - a + 1)) (le_run (chain (R + 3 + Cr) 1 (R - min R (b - 1))) N)
    exact Nat.le_trans (bestYC_mono' _ _ (by omega)) (Nat.le_trans h2 h1)
  · rw [length_rectK]
    have h1 := bestYC_Crows Ys C Cr (R - b + 1) R N (by omega)
    rw [show R - (R - b + 1) = b - 1 by omega] at h1
    have hq := Phase.quad_rows_move (R + 3 + Cr) (R - b + 1) N (a - Cr - 1) (by omega) hR (by omega) (by omega)
    exact Nat.le_trans (bestYC_mono' _ _ (by rw [Nat.mul_comm]; omega)) h1

theorem qMove_pay_Y (Cs : QN) (C Cr R a b N : Nat) (hC : C ≤ Cr) (hR : R + 1 + Cr ≤ N) (hC1 : C + 1 ≤ N)
    (hlive : QLiveN (.opn C Cr R) (a, b)) (ha : 1 ≤ a) (hb : 1 ≤ b) (hsz : a + b + 1 ≤ N) :
    bestYC Cs (qMove 99 1 (.opn C Cr R) a b).1 (N + 1 + (qMove 99 1 (.opn C Cr R) a b).2.length) ≤
      bestYC Cs (.opn C Cr R) N := by
  simp only [QLiveN] at hlive
  simp only [qMove]
  split
  · rw [length_rectK]
    have h1 := bestYC_Yrows Cs C Cr (R - min R (b - 1)) R N (by omega)
    have h2 := bestYC_Ycols Cs Cr (R - (R - min R (b - 1))) (C - a + 1) C
      (run (chain (R + 1 + Cr) 1 (R - min R (b - 1))) N) (by omega)
    rw [show R - (R - min R (b - 1)) = min R (b - 1) by omega, show C - (C - a + 1) = a - 1 by omega] at h2
    rw [show R - (R - min R (b - 1)) = min R (b - 1) by omega] at h1
    have hq := Phase.quad_rows_move (C + 1) (C - a + 1) N (b - 1) (by omega) hC1 (by omega) (by omega)
    have hm := run_mono (chain (C + 1) 1 (C - a + 1)) (le_run (chain (R + 1 + Cr) 1 (R - min R (b - 1))) N)
    exact Nat.le_trans (bestYC_mono' _ _ (by omega)) (Nat.le_trans h2 h1)
  · rw [length_rectK]
    have h1 := bestYC_Yrows Cs C Cr (R - b + 1) R N (by omega)
    rw [show R - (R - b + 1) = b - 1 by omega] at h1
    have hq := Phase.quad_rows_move (R + 1 + Cr) (R - b + 1) N (a - Cr - 1) (by omega) hR (by omega) (by omega)
    exact Nat.le_trans (bestYC_mono' _ _ (by rw [Nat.mul_comm]; omega)) h1

theorem stepY_move (pm : YCM o) (A : Tree → Prop) (s : YS) (M : Nat) (hok : s.Ok (M + s.extra.length))
    (hrel : RelY pm A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (h1 : (pm.m.pt t).1 = 1) (C Cr R : Nat)
    (hu : s.Ys = .opn C Cr R) (hl0 : QLiveN (.opn C Cr R) (pm.yq (pm.m.pt t))) :
    ∃ s' : YS, s'.Ok (M + 1 + s'.extra.length) ∧ RelY pm (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨ha1, hb1, hts⟩ := pm.infoY hto h1
  generalize hab : pm.yq (pm.m.pt t) = ab at ha1 hb1 hts hl0
  obtain ⟨a, b⟩ := ab
  simp only at ha1 hb1 hts
  obtain ⟨hokY, hokC⟩ := hok
  rw [hu] at hokY
  obtain ⟨hC, hR, hC1⟩ := hokY
  generalize hN : M + s.extra.length = N at hR hC1 hokC
  refine ⟨⟨s.Cs, (qMove 99 1 (.opn C Cr R) a b).1, s.paths, s.extra ++ (qMove 99 1 (.opn C Cr R) a b).2⟩,
    ⟨?_, QOk.mono hokC (show N ≤ M + 1 + (s.extra ++ (qMove 99 1 (.opn C Cr R) a b).2).length by
      simp only [List.length_append]; omega)⟩,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · have hl1 := hl0; simp only [QLiveN] at hl1
    simp only [qMove, List.length_append]; split <;> simp only [QOk] <;> omega
  · have ht' := hrel.1 t' h
    rcases hrel.2 t' h with hx | hp | ⟨h1', hl⟩ | hc
    · exact Or.inl (List.mem_append_left _ hx)
    · exact Or.inr (Or.inl hp)
    · obtain ⟨hu1, hw1, -⟩ := pm.infoY ht' h1'
      rw [hu] at hl
      have hk : ¬ (a ≤ (pm.yq (pm.m.pt t')).1 ∧ b ≤ (pm.yq (pm.m.pt t')).2) := fun ⟨c1, c2⟩ =>
        hne (pm.yord t t' hto ht' h1 h1' (by rw [hab]; exact c1) (by rw [hab]; exact c2))
      rcases qMove_cover 99 1 C Cr R a b _ _ hC hl0 hl hu1 hw1 hk with h' | h'
      · exact Or.inr (Or.inr (Or.inl ⟨h1', h'⟩))
      · exact Or.inl (List.mem_append_right _ (by rw [pm.key_Y h1']; exact h'))
    · exact Or.inr (Or.inr (Or.inr hc))
  · show (if s.paths then 2 else 1) * bestYC _ _ (M + 1 + (s.extra ++ _).length) - (M + 1) + 1 ≤
      (if s.paths then 2 else 1) * bestYC s.Cs s.Ys (M + s.extra.length) - M
    dsimp only
    rw [List.length_append, hN, hu]
    have key := qMove_pay_Y s.Cs C Cr R a b N hC (by omega) (by omega) hl0 ha1 hb1 (by omega)
    rw [show M + 1 + (s.extra.length + (qMove 99 1 (.opn C Cr R) a b).2.length) =
      N + 1 + (qMove 99 1 (.opn C Cr R) a b).2.length by omega]
    have := le_bestYC s.Cs (qMove 99 1 (.opn C Cr R) a b).1 (N + 1 + (qMove 99 1 (.opn C Cr R) a b).2.length)
    split <;> omega

theorem stepC_move (pm : YCM o) (A : Tree → Prop) (s : YS) (M : Nat) (hok : s.Ok (M + s.extra.length))
    (hrel : RelY pm A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (h2 : (pm.m.pt t).1 = 2) (C Cr R : Nat)
    (hu : s.Cs = .opn C Cr R) (hl0 : QLiveN (.opn C Cr R) (pm.cq (pm.m.pt t))) :
    ∃ s' : YS, s'.Ok (M + 1 + s'.extra.length) ∧ RelY pm (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨ha1, hb1, hts⟩ := pm.infoC hto h2
  generalize hab : pm.cq (pm.m.pt t) = ab at ha1 hb1 hts hl0
  obtain ⟨a, b⟩ := ab
  simp only at ha1 hb1 hts
  obtain ⟨hokY, hokC⟩ := hok
  rw [hu] at hokC
  obtain ⟨hC, hR, hC1⟩ := hokC
  generalize hN : M + s.extra.length = N at hR hC1 hokY
  refine ⟨⟨(qMove 98 3 (.opn C Cr R) a b).1, s.Ys, s.paths, s.extra ++ (qMove 98 3 (.opn C Cr R) a b).2⟩,
    ⟨QOk.mono hokY (show N ≤ M + 1 + (s.extra ++ (qMove 98 3 (.opn C Cr R) a b).2).length by
      simp only [List.length_append]; omega), ?_⟩,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · have hl1 := hl0; simp only [QLiveN] at hl1
    simp only [qMove, List.length_append]; split <;> simp only [QOk] <;> omega
  · have ht' := hrel.1 t' h
    rcases hrel.2 t' h with hx | hp | hy | ⟨h2', hl⟩
    · exact Or.inl (List.mem_append_left _ hx)
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hy))
    · obtain ⟨hu1, hw1, -⟩ := pm.infoC ht' h2'
      rw [hu] at hl
      have hk : ¬ (a ≤ (pm.cq (pm.m.pt t')).1 ∧ b ≤ (pm.cq (pm.m.pt t')).2) := fun ⟨c1, c2⟩ =>
        hne (pm.cord t t' hto ht' h2 h2' (by rw [hab]; exact c1) (by rw [hab]; exact c2))
      rcases qMove_cover 98 3 C Cr R a b _ _ hC hl0 hl hu1 hw1 hk with h' | h'
      · exact Or.inr (Or.inr (Or.inr ⟨h2', h'⟩))
      · exact Or.inl (List.mem_append_right _ (by rw [pm.key_C h2']; exact h'))
  · show (if s.paths then 2 else 1) * bestYC _ _ (M + 1 + (s.extra ++ _).length) - (M + 1) + 1 ≤
      (if s.paths then 2 else 1) * bestYC s.Cs s.Ys (M + s.extra.length) - M
    dsimp only
    rw [List.length_append, hN, hu]
    have key := qMove_pay_C s.Ys C Cr R a b N hC (by omega) (by omega) hl0 ha1 hb1 (by omega)
    rw [show M + 1 + (s.extra.length + (qMove 98 3 (.opn C Cr R) a b).2.length) =
      N + 1 + (qMove 98 3 (.opn C Cr R) a b).2.length by omega]
    have := le_bestYC (qMove 98 3 (.opn C Cr R) a b).1 s.Ys (N + 1 + (qMove 98 3 (.opn C Cr R) a b).2.length)
    split <;> omega

/-! ## Path moves -/

def survY (q : QN) (v : Nat) : List Pt :=
  match q with
  | .unop => cutQ 99 v
  | .opn C Cr R => cutColsQ 99 v C ++ cutRowsQ 99 v Cr R

def survC (q : QN) (v : Nat) : List Pt :=
  match q with
  | .unop => cutQ 98 (v - 1)
  | .opn C Cr R => cutColsQ 98 (v - 1) C ++ cutRowsQ 98 (v - 1) Cr R

theorem tsum_ge_n {m : Nat} : ∀ n, n ≤ m → n ≤ tsum m n
  | 0, _ => Nat.zero_le _
  | n + 1, h => by have := tsum_ge_n (m := m) n (by omega); simp only [tsum]; omega

theorem cutC_empty (Cr x0 : Nat) (_hx : 1 ≤ x0) : cutC (.opn 0 Cr 0) 1 x0 = (.opn 0 Cr 0, 0) := by
  simp only [cutC]; congr 1 <;> simp <;> omega

theorem playY (Cr : Nat) (Ys : QN) (Z v : Nat) (hok : QOk Ys 1 Z) (hZ : 7 ≤ Z) (hv : v ≤ Z) :
    (survY Ys v).length ≤ 2 * (bestYC (.opn 0 Cr 0) Ys Z - Z) := by
  cases Ys with
  | opn Yc Yr R =>
    simp only [QOk] at hok
    simp only [survY, List.length_append, length_cutColsQ, length_cutRowsQ]
    have h1 := bestYC_Yrows (.opn 0 Cr 0) Yc Yr R R Z (Nat.le_refl _)
    have h2 := bestYC_Ycols (.opn 0 Cr 0) Yr (R - R) Yc Yc (run (chain (R + 1 + Yr) 1 R) Z) (Nat.le_refl _)
    have h3 := le_bestYC (.opn 0 Cr 0) (.opn (Yc - Yc) Yr (R - R))
      (run (chain (Yc + 1) 1 Yc) (run (chain (R + 1 + Yr) 1 R) Z))
    have gR := chain_gain_ge R (R + 1 + Yr) Z (by omega) (by omega)
    have gC := chain_gain_ge Yc (Yc + 1) Z (by omega) (by omega)
    have gm := gain_mono (chain (Yc + 1) 1 Yc) (le_run (chain (R + 1 + Yr) 1 R) Z)
    rw [show Z - (R + 1 + Yr) + R - 1 = Z - 2 - Yr by omega] at gR
    rw [show Z - (Yc + 1) + Yc - 1 = Z - 2 by omega] at gC
    have m1 := tsum_mono (show v - 2 ≤ Z - 2 by omega) Yc
    have m2 := tsum_mono (show v - 2 - Yr ≤ Z - 2 - Yr by omega) R
    simp only [Phase.gain] at gR gC
    have := le_run (chain (R + 1 + Yr) 1 R) Z
    have := le_run (chain (Yc + 1) 1 Yc) (run (chain (R + 1 + Yr) 1 R) Z)
    omega
  | unop =>
    simp only [survY, length_cutQ]
    have hmem : (1, Z - 2) ∈ openPairs 1 Z := mem_openPairs.mpr ⟨Nat.le_refl _, by omega, by omega⟩
    have ho := bestYC_Yopen (.opn 0 Cr 0) Z 1 (Z - 2) hmem
    rw [cutC_empty Cr (Z - 2 - 1) (by omega)] at ho
    simp only [Nat.add_zero] at ho
    have h1 := bestYC_Yrows (.opn 0 Cr 0) (1 - 1) (1 - 1) (Z - 2 - 1) (Z - 2 - 1) (Z + 1) (Nat.le_refl _)
    have h3 := le_bestYC (.opn 0 Cr 0) (.opn (1 - 1) (1 - 1) (Z - 2 - 1 - (Z - 2 - 1)))
      (run (chain (Z - 2 - 1 + 1 + (1 - 1)) 1 (Z - 2 - 1)) (Z + 1))
    have gR := chain_gain_ge (Z - 2 - 1) (Z - 2 - 1 + 1 + (1 - 1)) (Z + 1) (by omega) (by omega)
    rw [show Z + 1 - (Z - 2 - 1 + 1 + (1 - 1)) + (Z - 2 - 1) - 1 = Z - 1 by omega] at gR
    simp only [Phase.gain] at gR
    have hm1 : tsum (v - 2) (v - 2) ≤ tsum (Z - 2) (Z - 2) :=
      Nat.le_trans (tsum_mono (by omega) _) (Phase.tsum_mono_n _ (by omega))
    have hm2 : tsum (Z - 2) (Z - 2) ≤ tsum (Z - 1) (Z - 3) + 2 := by
      have h1 := tsum_mono (show Z - 2 ≤ Z - 1 by omega) (Z - 2)
      have h2 : tsum (Z - 1) (Z - 2) = tsum (Z - 1) (Z - 3) + ((Z - 1) - (Z - 3)) := by
        rw [show Z - 2 = (Z - 3) + 1 by omega]; rfl
      omega
    rw [show Z - 2 - 1 = Z - 3 by omega] at gR h1 h3 ho
    have := le_run (chain (Z - 3 + 1 + (1 - 1)) 1 (Z - 3)) (Z + 1)
    omega

theorem playC (Cs Ys : QN) (N : Nat) (hok : QOk Cs 3 N) (hN : 7 ≤ N) :
    ∃ Cr Z1, N ≤ Z1 ∧ bestYC (.opn 0 Cr 0) Ys Z1 ≤ bestYC Cs Ys N ∧
      ∀ v, v ≤ N → (survC Cs v).length ≤ 2 * (Z1 - N) := by
  cases Cs with
  | opn Cc Cr R =>
    simp only [QOk] at hok
    have h1 := bestYC_Crows Ys Cc Cr R R N (Nat.le_refl _)
    have h2 := bestYC_Ccols Ys Cr (R - R) Cc Cc (run (chain (R + 3 + Cr) 1 R) N) (Nat.le_refl _)
    simp only [Nat.sub_self] at h1 h2
    refine ⟨Cr, run (chain (Cc + 3) 1 Cc) (run (chain (R + 3 + Cr) 1 R) N),
      Nat.le_trans (le_run _ N) (le_run _ _), Nat.le_trans h2 h1, fun v hv => ?_⟩
    simp only [survC, List.length_append, length_cutColsQ, length_cutRowsQ]
    have gR := chain_gain_ge R (R + 3 + Cr) N (by omega) (by omega)
    have gC := chain_gain_ge Cc (Cc + 3) N (by omega) (by omega)
    have gm := gain_mono (chain (Cc + 3) 1 Cc) (le_run (chain (R + 3 + Cr) 1 R) N)
    rw [show N - (R + 3 + Cr) + R - 1 = N - 4 - Cr by omega] at gR
    rw [show N - (Cc + 3) + Cc - 1 = N - 4 by omega] at gC
    simp only [Phase.gain] at gR gC
    have m1 := tsum_mono (show v - 1 - 2 ≤ (N - 4) + 1 by omega) Cc
    have m2 := tsum_mono (show v - 1 - 2 - Cr ≤ (N - 4 - Cr) + 1 by omega) R
    have s1 := tsum_succ_le (N - 4) Cc
    have s2 := tsum_succ_le (N - 4 - Cr) R
    have n1 := tsum_ge_n (m := N - 4) Cc (by omega)
    have n2 := tsum_ge_n (m := N - 4 - Cr) R (by omega)
    have := le_run (chain (R + 3 + Cr) 1 R) N
    have := le_run (chain (Cc + 3) 1 Cc) (run (chain (R + 3 + Cr) 1 R) N)
    omega
  | unop =>
    have hmem : (1, N - 4) ∈ openPairs 3 N := mem_openPairs.mpr ⟨Nat.le_refl _, by omega, by omega⟩
    have ho := bestYC_Copen Ys N 1 (N - 4) hmem
    have h1 := bestYC_Crows Ys 0 0 (N - 4 - 1) (N - 4 - 1) (N + 1) (Nat.le_refl _)
    simp only [Nat.sub_self, Nat.add_zero] at h1 ho
    refine ⟨0, run (chain (N - 4 - 1 + 3) 1 (N - 4 - 1)) (N + 1),
      Nat.le_trans (by omega) (le_run _ _), Nat.le_trans h1 ho, fun v hv => ?_⟩
    simp only [survC, length_cutQ]
    have gR := chain_gain_ge (N - 4 - 1) (N - 4 - 1 + 3) (N + 1) (by omega) (by omega)
    rw [show N + 1 - (N - 4 - 1 + 3) + (N - 4 - 1) - 1 = N - 3 by omega] at gR
    simp only [Phase.gain] at gR
    have hm1 : tsum (v - 1 - 2) (v - 1 - 2) ≤ tsum (N - 3) (N - 3) :=
      Nat.le_trans (tsum_mono (by omega) _) (Phase.tsum_mono_n _ (by omega))
    have hm2 : tsum (N - 3) (N - 3) = tsum (N - 3) (N - 5) + ((N - 3) - (N - 5)) + ((N - 3) - (N - 4)) := by
      rw [show N - 3 = (N - 5) + 1 + 1 by omega]
      simp only [tsum]; omega
    have hg1 : 1 ≤ tsum (N - 3) (N - 5) := Nat.le_trans (by omega) (tsum_ge_n (m := N - 3) (N - 5) (by omega))
    rw [show N - 4 - 1 = N - 5 by omega] at gR ⊢
    have := le_run (chain (N - 5 + 3) 1 (N - 5)) (N + 1)
    omega

theorem bestYC_empty (Z : Nat) : bestYC (.opn 0 0 0) (.opn 0 0 0) Z = Z := by
  unfold bestYC; simp

theorem stepY_path (pm : YCM o) (A : Tree → Prop) (s : YS) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : RelY pm A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (hp : s.paths = true) (h0 : (pm.m.pt t).1 = 0) :
    ∃ s' : YS, s'.Ok (M + 1 + s'.extra.length) ∧ RelY pm (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨hv1, hvs, -⟩ := pm.infoP hto h0
  generalize hv : (pm.m.pt t).2.1 = v at hv1 hvs
  have hvM : v ≤ M := by omega
  obtain ⟨hokY, hokC⟩ := hok
  let ex := s.extra ++ cutRay 0 v ++ survY s.Ys v ++ survC s.Cs v
  refine ⟨⟨.opn 0 0 0, .opn 0 0 0, false, ex⟩, ⟨by simp only [QOk]; omega, by simp only [QOk]; omega⟩,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => Or.inl ?_⟩, ?_⟩
  · have ht' := hrel.1 t' h
    rcases hrel.2 t' h with hx | ⟨-, h0'⟩ | ⟨h1', hl⟩ | ⟨h2', hl⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
    · obtain ⟨hv1', -, hb0⟩ := pm.infoP ht' h0'
      have hlt : (pm.m.pt t').2.1 < v := Classical.byContradiction fun hc =>
        hne (pm.pp t t' hto ht' h0 h0' (by omega))
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      unfold YCM.key
      simp only [h0', show (0:Nat) ≠ 1 by decide, show (0:Nat) ≠ 2 by decide, ite_false]
      rcases e : pm.m.pt t' with ⟨i', a', b'⟩
      rw [e] at h0' hv1' hlt hb0
      exact mem_cutRay.mpr ⟨h0', hv1', hlt, hb0⟩
    · obtain ⟨ha1, hb1, -⟩ := pm.infoY ht' h1'
      have hlt : (pm.yq (pm.m.pt t')).1 + (pm.yq (pm.m.pt t')).2 + 1 ≤ v := Classical.byContradiction fun hc =>
        hne (pm.pY t t' hto ht' h0 h1' (by omega))
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [pm.key_Y h1']
      generalize pm.yq (pm.m.pt t') = ab at ha1 hb1 hlt hl
      obtain ⟨a, b⟩ := ab
      simp only at ha1 hb1 hlt
      unfold survY
      cases hq : s.Ys with
      | unop => exact mem_cutQ.mpr ⟨rfl, ha1, hb1, hlt⟩
      | opn C Cr R =>
        rw [hq] at hl; simp only [QLiveN] at hl
        rcases hl with hl | ⟨hl1, hl2⟩
        · exact List.mem_append_left _ (mem_cutColsQ.mpr ⟨rfl, ha1, hl, hb1, hlt⟩)
        · exact List.mem_append_right _ (mem_cutRowsQ.mpr ⟨rfl, hl1, hb1, hl2, hlt⟩)
    · obtain ⟨ha1, hb1, -⟩ := pm.infoC ht' h2'
      have hlt : (pm.cq (pm.m.pt t')).1 + (pm.cq (pm.m.pt t')).2 + 1 ≤ v - 1 := Classical.byContradiction fun hc =>
        hne (pm.pC t t' hto ht' h0 h2' (by omega))
      refine List.mem_append_right _ ?_
      rw [pm.key_C h2']
      generalize pm.cq (pm.m.pt t') = ab at ha1 hb1 hlt hl
      obtain ⟨a, b⟩ := ab
      simp only at ha1 hb1 hlt
      unfold survC
      cases hq : s.Cs with
      | unop => exact mem_cutQ.mpr ⟨rfl, ha1, hb1, hlt⟩
      | opn C Cr R =>
        rw [hq] at hl; simp only [QLiveN] at hl
        rcases hl with hl | ⟨hl1, hl2⟩
        · exact List.mem_append_left _ (mem_cutColsQ.mpr ⟨rfl, ha1, hl, hb1, hlt⟩)
        · exact List.mem_append_right _ (mem_cutRowsQ.mpr ⟨rfl, hl1, hb1, hl2, hlt⟩)
  · generalize hN : M + s.extra.length = N at hokY hokC
    have hvN : v ≤ N := by omega
    obtain ⟨Cr, Z1, hZ1, hb, hsC⟩ := playC s.Cs s.Ys N hokC (by omega)
    have hsY := playY Cr s.Ys Z1 v (QOk.mono hokY hZ1) (by omega) (by omega)
    have hC := hsC v hvN
    have e1 : YS.phi ⟨.opn 0 0 0, .opn 0 0 0, false, ex⟩ (M + 1) =
        s.extra.length + (v - 1) + (survY s.Ys v).length + (survC s.Cs v).length := by
      simp only [YS.phi, bestYC_empty, Bool.false_eq_true, ite_false, Nat.one_mul, ex, List.length_append,
        length_cutRay]
      omega
    have e2 : s.phi M = 2 * bestYC s.Cs s.Ys N - M := by simp [YS.phi, hp, hN]
    rw [e1, e2]
    have := le_bestYC (.opn 0 Cr 0) s.Ys Z1
    omega

theorem stepY (pm : YCM o) (A : Tree → Prop) (s : YS) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : RelY pm A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) :
    ∃ s' : YS, s'.Ok (M + 1 + s'.extra.length) ∧ RelY pm (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  rcases hrel.2 t ht with hx | ⟨hp, h0⟩ | ⟨h1, hl⟩ | ⟨h2, hl⟩
  · exact stepY_tok pm A s M hok hrel t ht hx
  · exact stepY_path pm A s M hM hok hrel t ht hsz hp h0
  · cases hq : s.Ys with
    | unop => exact stepY_open pm A s M hok hrel t ht hsz h1 hq
    | opn C Cr R => rw [hq] at hl; exact stepY_move pm A s M hok hrel t ht hsz h1 C Cr R hq hl
  · cases hq : s.Cs with
    | unop => exact stepC_open pm A s M hok hrel t ht hsz h2 hq
    | opn C Cr R => rw [hq] at hl; exact stepC_move pm A s M hok hrel t ht hsz h2 C Cr R hq hl

theorem pmY_bound (pm : YCM o) (seq : List Tree) (h : Continues o seq) :
    seq.length - 3 ≤ YS.phi ⟨.unop, .unop, true, []⟩ 7 := by
  suffices key : ∀ n k (s : YS), seq.length - k = n → 3 ≤ k → s.Ok (k + 4 + s.extra.length) →
      RelY pm (AliveAt o seq k) s → seq.length - k ≤ s.phi (k + 4) by
    refine key _ 3 _ rfl (Nat.le_refl _) ⟨trivial, trivial⟩ ⟨fun t ht => ht.1, fun t ht => ?_⟩
    rcases pm.info t ht.1 with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨h2, -⟩
    · exact Or.inr (Or.inl ⟨rfl, h0⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, trivial⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h2, trivial⟩))
  intro n
  induction n with
  | zero => intro k s hn _ _ _; omega
  | succ n ih =>
    intro k s hn hk hok hrel
    have hks : k < seq.length := by omega
    have hA : AliveAt o seq k seq[k] :=
      ⟨fun x hx => h.2.2 x hx k hks hk, fun j hj h3 hjk => h.2.1 j k hjk hks h3⟩
    have hsz : seq[k].size ≤ k + 4 := h.1 k hks hk
    obtain ⟨s', hok', hrel', hphi⟩ := stepY pm (AliveAt o seq k) s (k + 4) (by omega) hok hrel seq[k] hA hsz
    have hrel'' : RelY pm (AliveAt o seq (k + 1)) s' :=
      ⟨fun t ht => ht.1, fun t ht => hrel'.2 t ⟨⟨ht.1, fun j hj h3 hjk => ht.2 j hj h3 (by omega)⟩,
        ht.2 k hks hk (by omega)⟩⟩
    have e : k + 4 + 1 = k + 1 + 4 := by omega
    rw [e] at hphi hok'
    have := ih (k + 1) s' (by omega) (by omega) hok' hrel''
    omega

theorem initY_val : YS.phi ⟨.unop, .unop, true, []⟩ 7 ≤ restBound := by native_decide
