import TreeCert.Op20Arith

/-!
# Opening #20, stage B: after plane 1's first move

Strips: F3 rows `y ≤ a` (all `p`), F3 columns `p ≤ b` (all `y`), F4 rows `r ≤ f` (sorted coordinates,
all `p ≥ r`), the ray (if `R`), plane-1 rows `y ≤ r1`. Potential: the best interleaving of the higher
strips (`sched4`), then the plane-1 rows, doubled for the paths.
-/

open Tree Phase MP

def key20 (p : Pt) : Pt := if p.1 = 4 then (4, max p.2.1 p.2.2, min p.2.1 p.2.2) else p

theorem infoP20 {t : Tree} (ht : Alive o20 t) (h0 : (k20.pt t).1 = 0) :
    1 ≤ (k20.pt t).2.1 ∧ Equiv t (pth ((k20.pt t).2.1 - 1)) ∧ t.size = (k20.pt t).2.1 ∧ (k20.pt t).2.2 = 0 := by
  rcases info20 ht with h | h | h | h | h
  · exact h.2
  all_goals omega

theorem infoV20 {t : Tree} (ht : Alive o20 t) (h1 : (k20.pt t).1 = 1) :
    1 ≤ (k20.pt t).2.2 ∧ (k20.pt t).2.2 ≤ (k20.pt t).2.1 ∧ t.size = 1 + (k20.pt t).2.1 + (k20.pt t).2.2 ∧
      Equiv t (V3 1 (k20.pt t).2.1 (k20.pt t).2.2) := by
  rcases info20 ht with h | h | h | h | h
  · omega
  · exact h.2
  all_goals omega

theorem infoR20 {t : Tree} (ht : Alive o20 t) (h2 : (k20.pt t).1 = 2) :
    1 ≤ (k20.pt t).2.1 ∧ (k20.pt t).2.2 = 0 ∧ t.size = 3 + (k20.pt t).2.1 ∧ Equiv t (Q3 2 (k20.pt t).2.1) := by
  rcases info20 ht with h | h | h | h | h
  · omega
  · omega
  · exact h.2
  all_goals omega

theorem infoF3 {t : Tree} (ht : Alive o20 t) (h3 : (k20.pt t).1 = 3) :
    1 ≤ (k20.pt t).2.1 ∧ 1 ≤ (k20.pt t).2.2 ∧ t.size = 3 + (k20.pt t).2.1 + (k20.pt t).2.2 ∧
      Equiv t (F3t (k20.pt t).2.1 (k20.pt t).2.2) := by
  rcases info20 ht with h | h | h | h | h
  · omega
  · omega
  · omega
  · exact h.2
  · omega

/-- F4 trees in sorted coordinates `(hi, lo)`. -/
theorem infoF4 {t : Tree} (ht : Alive o20 t) (h4 : (k20.pt t).1 = 4) :
    1 ≤ (key20 (k20.pt t)).2.2 ∧ (key20 (k20.pt t)).2.2 ≤ (key20 (k20.pt t)).2.1 ∧
      t.size = 5 + (key20 (k20.pt t)).2.1 + (key20 (k20.pt t)).2.2 ∧
      Equiv t (F4t (key20 (k20.pt t)).2.1 (key20 (k20.pt t)).2.2) := by
  rcases info20 ht with h | h | h | h | ⟨-, hp, hr, hs, he⟩
  any_goals omega
  simp only [key20, h4, ite_true]
  refine ⟨by omega, by omega, by omega, ?_⟩
  by_cases hc : (k20.pt t).2.2 ≤ (k20.pt t).2.1
  · rw [Nat.max_eq_left hc, Nat.min_eq_right hc]; exact he
  · rw [Nat.max_eq_right (by omega), Nat.min_eq_left (by omega)]
    exact Equiv.trans he (F4t_swap _ _)

theorem key20_fst (p : Pt) : (key20 p).1 = p.1 := by
  unfold key20; split <;> simp_all

theorem key20_ne4 {p : Pt} (h : p.1 ≠ 4) : key20 p = p := by unfold key20; simp [h]

theorem key20_eq {t t' : Tree} (ht : Alive o20 t) (ht' : Alive o20 t') (h : key20 (k20.pt t) = key20 (k20.pt t')) :
    Emb t t' := by
  have hf : (k20.pt t).1 = (k20.pt t').1 := by rw [← key20_fst, h, key20_fst]
  by_cases h4 : (k20.pt t).1 = 4
  · obtain ⟨-, -, -, he⟩ := infoF4 ht h4
    obtain ⟨-, -, -, he'⟩ := infoF4 ht' (by omega)
    rw [h] at he
    exact Equiv.trans3 he he' (Emb.refl _)
  · rw [key20_ne4 h4, key20_ne4 (by omega)] at h
    exact k20.ord t t' ht ht' (by rw [h]) (by rw [h]; exact ptle_refl _ _)

structure SB where
  a : Nat
  b : Nat
  f : Nat
  R : Bool
  r1 : Nat
  paths : Bool
  extra : List Pt

namespace SB

def chA (s : SB) : List Nat := chain (s.a + 3) 1 s.a
def chB (s : SB) : List Nat := chain (s.b + 3) 1 s.b
def chF (s : SB) : List Nat := chain (2 * s.f + 4) 2 s.f
def chR (s : SB) : List Nat := if s.R then [3] else []

def FB (s : SB) (Z : Nat) : Nat := run (rows 1 (some s.r1) 0) (sched4 s.chA s.chB s.chF s.chR Z)

def phi (s : SB) (M : Nat) : Nat := (if s.paths then 2 else 1) * s.FB (M + s.extra.length) - M

def Live (s : SB) (t : Tree) : Prop :=
  key20 (k20.pt t) ∈ s.extra ∨ (s.paths = true ∧ (k20.pt t).1 = 0) ∨
    ((k20.pt t).1 = 1 ∧ (k20.pt t).2.2 ≤ s.r1) ∨ ((k20.pt t).1 = 2 ∧ s.R = true) ∨
    ((k20.pt t).1 = 3 ∧ ((k20.pt t).2.2 ≤ s.a ∨ (k20.pt t).2.1 ≤ s.b)) ∨
    ((k20.pt t).1 = 4 ∧ (key20 (k20.pt t)).2.2 ≤ s.f)

def Ok (s : SB) (N : Nat) : Prop :=
  2 * s.r1 + 4 ≤ N ∧ s.a ≤ s.r1 ∧ (s.b = 0 ∨ s.b < s.r1) ∧ (s.f = 0 ∨ s.f < s.r1) ∧ (s.R = false ∨ 1 ≤ s.r1)

theorem le_FB (s : SB) (Z : Nat) : Z ≤ s.FB Z :=
  Nat.le_trans (le_sched4 _ _ _ _ Z) (le_run _ _)

theorem FB_mono (s : SB) {Z Z' : Nat} (h : Z ≤ Z') : s.FB Z ≤ s.FB Z' :=
  run_mono _ (sched4_mono' _ _ _ _ h)

end SB

def RelB (A : Tree → Prop) (s : SB) : Prop := (∀ t, A t → Alive o20 t) ∧ ∀ t, A t → s.Live t

theorem SB.phi_dec (s s' : SB) (M : Nat) (hp : s'.paths = s.paths)
    (h : s'.FB (M + 1 + s'.extra.length) ≤ s.FB (M + s.extra.length)) : s'.phi (M + 1) + 1 ≤ s.phi M := by
  unfold SB.phi; rw [hp]
  have := s'.le_FB (M + 1 + s'.extra.length)
  split <;> omega

theorem stepB_tok (A : Tree → Prop) (s : SB) (M : Nat) (hok : s.Ok (M + s.extra.length)) (hrel : RelB A s)
    (t : Tree) (ht : A t) (hx : key20 (k20.pt t) ∈ s.extra) :
    ∃ s' : SB, s'.Ok (M + 1 + s'.extra.length) ∧ RelB (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hlen := List.length_erase_of_mem hx
  have hpos : 0 < s.extra.length := List.length_pos_of_mem hx
  have eN : M + 1 + (s.extra.erase (key20 (k20.pt t))).length = M + s.extra.length := by omega
  refine ⟨{ s with extra := s.extra.erase (key20 (k20.pt t)) }, ?_, ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩,
    SB.phi_dec _ _ M rfl (by show SB.FB _ _ ≤ _; rw [eN]; exact Nat.le_refl _)⟩
  · show SB.Ok _ (M + 1 + (s.extra.erase (key20 (k20.pt t))).length)
    rw [eN]; exact hok
  · rcases hrel.2 t' h with hx' | hr
    · left
      show key20 (k20.pt t') ∈ s.extra.erase (key20 (k20.pt t))
      by_cases he : key20 (k20.pt t') = key20 (k20.pt t)
      · exact absurd (key20_eq (hrel.1 t ht) (hrel.1 t' h) he.symm) hne
      · exact (List.mem_erase_of_ne he).mpr hx'
    · exact Or.inr hr

/-! ## Removing the top of one strip -/

theorem SB.FB_preA (s : SB) (n : Nat) (hn : n ≤ s.a) (Z : Nat) :
    SB.FB { s with a := s.a - n } (run (chain (s.a + 3) 1 n) Z) ≤ s.FB Z := by
  unfold SB.FB SB.chA
  have hs : chain (s.a + 3) 1 s.a = chain (s.a + 3) 1 n ++ chain (s.a - n + 3) 1 (s.a - n) := by
    have := chain_append 1 n (s.a - n) (s.a + 3)
    rw [show n + (s.a - n) = s.a by omega, show s.a + 3 - n * 1 = s.a - n + 3 by omega] at this
    exact this
  simp only
  rw [hs]
  exact run_mono _ (sched4_pA _ _ _ _ _ Z)

theorem SB.FB_preB (s : SB) (n : Nat) (hn : n ≤ s.b) (Z : Nat) :
    SB.FB { s with b := s.b - n } (run (chain (s.b + 3) 1 n) Z) ≤ s.FB Z := by
  unfold SB.FB SB.chB
  have hs : chain (s.b + 3) 1 s.b = chain (s.b + 3) 1 n ++ chain (s.b - n + 3) 1 (s.b - n) := by
    have := chain_append 1 n (s.b - n) (s.b + 3)
    rw [show n + (s.b - n) = s.b by omega, show s.b + 3 - n * 1 = s.b - n + 3 by omega] at this
    exact this
  simp only
  rw [hs]
  exact run_mono _ (sched4_pB _ _ _ _ _ Z)

theorem SB.FB_preF (s : SB) (n : Nat) (hn : n ≤ s.f) (Z : Nat) :
    SB.FB { s with f := s.f - n } (run (chain (2 * s.f + 4) 2 n) Z) ≤ s.FB Z := by
  unfold SB.FB SB.chF
  have hs : chain (2 * s.f + 4) 2 s.f = chain (2 * s.f + 4) 2 n ++ chain (2 * (s.f - n) + 4) 2 (s.f - n) := by
    have := chain_append 2 n (s.f - n) (2 * s.f + 4)
    rw [show n + (s.f - n) = s.f by omega, show 2 * s.f + 4 - n * 2 = 2 * (s.f - n) + 4 by omega] at this
    exact this
  simp only
  rw [hs]
  exact run_mono _ (sched4_pC _ _ _ _ _ Z)

theorem SB.FB_preR (s : SB) (hR : s.R = true) (Z : Nat) :
    SB.FB { s with R := false } (g 3 Z) ≤ s.FB Z := by
  unfold SB.FB SB.chR
  simp only [hR, ite_true, Bool.false_eq_true, ite_false]
  exact run_mono _ (sched4_D 3 _ _ _ [] Z)

/-! ## Moves inside a strip -/

theorem stepB_A (A : Tree → Prop) (s : SB) (M : Nat) (_hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : RelB A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (h3 : (k20.pt t).1 = 3)
    (hya : (k20.pt t).2.2 ≤ s.a) :
    ∃ s' : SB, s'.Ok (M + 1 + s'.extra.length) ∧ RelB (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨hp1, hy1, hts, he⟩ := infoF3 hto h3
  generalize hp : (k20.pt t).2.1 = p at hp1 hts he
  generalize hy : (k20.pt t).2.2 = y at hy1 hts he hya
  generalize hN : M + s.extra.length = N at hok
  let toks := rectK 3 1 (p - 1) y (s.a + 1 - y)
  refine ⟨{ s with a := s.a - (s.a + 1 - y), extra := s.extra ++ toks }, ?_,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, SB.phi_dec _ _ M rfl ?_⟩
  · obtain ⟨h1, h2, h3', h4, h5⟩ := hok
    exact ⟨by simp only [List.length_append]; omega, by simp only; omega, h3', h4, h5⟩
  · rcases hrel.2 t' h with hx | hp' | hv | hr | ⟨h3', hl⟩ | hf
    · exact Or.inl (List.mem_append_left _ hx)
    · exact Or.inr (Or.inl hp')
    · exact Or.inr (Or.inr (Or.inl hv))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    · obtain ⟨hp1', hy1', -, he'⟩ := infoF3 (hrel.1 t' h) h3'
      by_cases hc : (k20.pt t').2.2 < y ∨ (k20.pt t').2.1 ≤ s.b
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3', by simp only; omega⟩))))
      · have hlt : (k20.pt t').2.1 < p := Classical.byContradiction fun hc' =>
          hne (Equiv.trans3 he he' (F3_le_F3 (by omega) (by omega)))
        refine Or.inl (List.mem_append_right _ ?_)
        rw [key20_ne4 (by omega)]
        rcases e : k20.pt t' with ⟨i, a', b'⟩
        rw [e] at h3' hl hc hlt hp1' hy1'
        simp only at h3' hl hc hlt hp1' hy1'
        subst h3'
        exact mem_rectK (by omega) (by omega) (by omega) (by omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hf))))
  · show SB.FB _ (M + 1 + (s.extra ++ toks).length) ≤ s.FB (M + s.extra.length)
    rw [List.length_append, length_rectK, hN]
    have hq := Phase.quad_rows_move (s.a + 3) (s.a + 1 - y) N (p - 1) (by omega) (by have := hok.1; have := hok.2.1; omega)
      (by omega) (by omega)
    refine Nat.le_trans (SB.FB_mono _ ?_) (SB.FB_preA s (s.a + 1 - y) (by omega) N)
    rw [Nat.mul_comm] at hq; omega

theorem stepB_B (A : Tree → Prop) (s : SB) (M : Nat) (_hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : RelB A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (h3 : (k20.pt t).1 = 3)
    (hpb : (k20.pt t).2.1 ≤ s.b) :
    ∃ s' : SB, s'.Ok (M + 1 + s'.extra.length) ∧ RelB (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨hp1, hy1, hts, he⟩ := infoF3 hto h3
  generalize hp : (k20.pt t).2.1 = p at hp1 hts he hpb
  generalize hy : (k20.pt t).2.2 = y at hy1 hts he
  generalize hN : M + s.extra.length = N at hok
  let toks := rectK 3 p (s.b + 1 - p) 1 (y - 1)
  refine ⟨{ s with b := s.b - (s.b + 1 - p), extra := s.extra ++ toks }, ?_,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, SB.phi_dec _ _ M rfl ?_⟩
  · obtain ⟨h1, h2, h3', h4, h5⟩ := hok
    exact ⟨by simp only [List.length_append]; omega, h2, by simp only; omega, h4, h5⟩
  · rcases hrel.2 t' h with hx | hp' | hv | hr | ⟨h3', hl⟩ | hf
    · exact Or.inl (List.mem_append_left _ hx)
    · exact Or.inr (Or.inl hp')
    · exact Or.inr (Or.inr (Or.inl hv))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    · obtain ⟨hp1', hy1', -, he'⟩ := infoF3 (hrel.1 t' h) h3'
      by_cases hc : (k20.pt t').2.1 < p ∨ (k20.pt t').2.2 ≤ s.a
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3', by simp only; omega⟩))))
      · have hlt : (k20.pt t').2.2 < y := Classical.byContradiction fun hc' =>
          hne (Equiv.trans3 he he' (F3_le_F3 (by omega) (by omega)))
        refine Or.inl (List.mem_append_right _ ?_)
        rw [key20_ne4 (by omega)]
        rcases e : k20.pt t' with ⟨i, a', b'⟩
        rw [e] at h3' hl hc hlt hp1' hy1'
        simp only at h3' hl hc hlt hp1' hy1'
        subst h3'
        exact mem_rectK (by omega) (by omega) (by omega) (by omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hf))))
  · show SB.FB _ (M + 1 + (s.extra ++ toks).length) ≤ s.FB (M + s.extra.length)
    rw [List.length_append, length_rectK, hN]
    have hb : s.b + 4 ≤ N := by
      obtain ⟨h1, -, h3', -⟩ := hok; omega
    have hq := Phase.quad_rows_move (s.b + 3) (s.b + 1 - p) N (y - 1) (by omega) (by omega) (by omega) (by omega)
    exact Nat.le_trans (SB.FB_mono _ (by omega)) (SB.FB_preB s (s.b + 1 - p) (by omega) N)

theorem stepB_F (A : Tree → Prop) (s : SB) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : RelB A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (h4 : (k20.pt t).1 = 4)
    (hrf : (key20 (k20.pt t)).2.2 ≤ s.f) :
    ∃ s' : SB, s'.Ok (M + 1 + s'.extra.length) ∧ RelB (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨hr1, hrp, hts, he⟩ := infoF4 hto h4
  generalize hP : (key20 (k20.pt t)).2.1 = P at hrp hts he
  generalize hr : (key20 (k20.pt t)).2.2 = r at hr1 hrp hts he hrf
  generalize hN : M + s.extra.length = N at hok
  let toks := tokRows 4 P r (s.f + 1 - r)
  refine ⟨{ s with f := s.f - (s.f + 1 - r), extra := s.extra ++ toks }, ?_,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, SB.phi_dec _ _ M rfl ?_⟩
  · obtain ⟨h1, h2, h3', h4', h5⟩ := hok
    exact ⟨by simp only [List.length_append]; omega, h2, h3', by simp only; omega, h5⟩
  · rcases hrel.2 t' h with hx | hp' | hv | hr' | hf3 | ⟨h4', hl⟩
    · exact Or.inl (List.mem_append_left _ hx)
    · exact Or.inr (Or.inl hp')
    · exact Or.inr (Or.inr (Or.inl hv))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hr')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf3))))
    · obtain ⟨hr1', hrp', -, he'⟩ := infoF4 (hrel.1 t' h) h4'
      by_cases hc : (key20 (k20.pt t')).2.2 < r
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h4', by simp only; omega⟩))))
      · have hlt : (key20 (k20.pt t')).2.1 < P := Classical.byContradiction fun hc' =>
          hne (Equiv.trans3 he he' (F4_le_F4 (by omega) (by omega)))
        refine Or.inl (List.mem_append_right _ ?_)
        have hk1 := key20_fst (k20.pt t')
        rcases e : key20 (k20.pt t') with ⟨i, a', b'⟩
        rw [e] at hc hlt hl hr1' hrp' hk1
        simp only at hc hlt hl hr1' hrp' hk1
        rw [h4'] at hk1
        subst hk1
        exact mem_tokRows.mpr ⟨rfl, by omega, by omega, hrp', hlt⟩
  · show SB.FB _ (M + 1 + (s.extra ++ toks).length) ≤ s.FB (M + s.extra.length)
    rw [List.length_append, length_tokRows, hN]
    have hf5 : 5 + 2 * s.f ≤ N := by obtain ⟨h1, -, -, h4', -⟩ := hok; omega
    have hg := plast 5 P r N (some s.f) hr1 hrp (by omega) hf5 hrf
    have hd : drows 5 r (some s.f) N = chain (2 * s.f + 4) 2 (s.f + 1 - r) := by
      unfold drows; simp only [MP.ht]; congr 1 <;> omega
    rw [hd] at hg
    have htok : tok P r (some s.f) = tsum (P - r) (s.f + 1 - r) := rfl
    exact Nat.le_trans (SB.FB_mono _ (by omega)) (SB.FB_preF s (s.f + 1 - r) (by omega) N)

theorem stepB_R (A : Tree → Prop) (s : SB) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : RelB A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (h2 : (k20.pt t).1 = 2) (hR : s.R = true) :
    ∃ s' : SB, s'.Ok (M + 1 + s'.extra.length) ∧ RelB (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨hx1, -, hts, he⟩ := infoR20 hto h2
  generalize hx : (k20.pt t).2.1 = x at hx1 hts he
  generalize hN : M + s.extra.length = N at hok
  refine ⟨{ s with R := false, extra := s.extra ++ cutRay 2 x }, ?_,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, SB.phi_dec _ _ M rfl ?_⟩
  · obtain ⟨h1, h2', h3', h4', h5⟩ := hok
    exact ⟨by simp only [List.length_append]; omega, h2', h3', h4', Or.inl rfl⟩
  · rcases hrel.2 t' h with hx' | hp' | hv | ⟨h2', -⟩ | hf3 | hf
    · exact Or.inl (List.mem_append_left _ hx')
    · exact Or.inr (Or.inl hp')
    · exact Or.inr (Or.inr (Or.inl hv))
    · obtain ⟨hx1', hb0, -, he'⟩ := infoR20 (hrel.1 t' h) h2'
      have hlt : (k20.pt t').2.1 < x := Classical.byContradiction fun hc =>
        hne (Equiv.trans3 he he' (R_le_R (by omega)))
      refine Or.inl (List.mem_append_right _ ?_)
      rw [key20_ne4 (by omega)]
      rcases e : k20.pt t' with ⟨i, a', b'⟩
      rw [e] at h2' hx1' hb0 hlt
      exact mem_cutRay.mpr ⟨h2', hx1', hlt, hb0⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf3))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hf))))
  · show SB.FB _ (M + 1 + (s.extra ++ cutRay 2 x).length) ≤ s.FB (M + s.extra.length)
    rw [List.length_append, length_cutRay, hN]
    refine Nat.le_trans (SB.FB_mono _ ?_) (SB.FB_preR s hR N)
    unfold g; omega

/-! ## Plane-1 moves -/

theorem chain_eq_len0 {A A' d n : Nat} (h : n = 0 ∨ A = A') : chain A d n = chain A' d n := by
  rcases h with rfl | rfl <;> rfl

theorem pos_of_mem_chain {A d n o : Nat} (h : o ∈ chain A d n) : 1 ≤ n := by
  cases n with
  | zero => simp [chain] at h
  | succ n => omega

theorem gapSum_le_len (N : Nat) : ∀ L : List Nat, gapSum N L ≤ L.length * N
  | [] => by simp [gapSum]
  | o :: L => by rw [gapSum_cons]; have := gapSum_le_len N L; simp only [List.length_cons, Nat.succ_mul]; omega

theorem stepB_plane (A : Tree → Prop) (s : SB) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : RelB A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (h1 : (k20.pt t).1 = 1)
    (hyr : (k20.pt t).2.2 ≤ s.r1) :
    ∃ s' : SB, s'.Ok (M + 1 + s'.extra.length) ∧ RelB (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨hy1, hxy, hts, he⟩ := infoV20 hto h1
  generalize hx : (k20.pt t).2.1 = x at hxy hts he
  generalize hy : (k20.pt t).2.2 = y at hy1 hxy hts he hyr
  generalize hN : M + s.extra.length = N at hok
  obtain ⟨hr1N, har, hbr, hfr, hRr⟩ := hok
  have hlegal : 1 + x + y ≤ N := by omega
  -- parameters of the cut
  obtain ⟨d, hd⟩ : ∃ d, d = if y = 1 then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = if y = 1 then 1 else y - 1 := ⟨_, rfl⟩
  have hp0y : (y = 1 ∧ d = 1 ∧ p0 = 1) ∨ (2 ≤ y ∧ d = 0 ∧ p0 = y - 1) := by
    subst hd hp0; split <;> omega
  obtain ⟨nR, hnR⟩ : ∃ nR, nR = if s.R = true ∧ y = 1 then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨nA, hnA⟩ : ∃ n, n = s.a + 1 - y := ⟨_, rfl⟩
  obtain ⟨nB, hnB⟩ : ∃ n, n = s.b + 1 - p0 := ⟨_, rfl⟩
  obtain ⟨nF, hnF⟩ : ∃ n, n = s.f + 1 - p0 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ n, n = s.r1 + 1 - y := ⟨_, rfl⟩
  let TP := tokRows 1 x y k
  let TA := rectK 3 1 (x - 2) y nA
  let TB := rectK 3 p0 nB 1 (x - 1)
  let TF := tokRows 4 (x - 1) p0 nF
  let TR : List Pt := if s.R = true ∧ y = 1 then cutRay 2 x else []
  have hTR : TR.length = nR * (x - 1) := by
    simp only [TR, hnR]; split <;> simp [length_cutRay]
  let s' : SB := ⟨s.a - nA, s.b - nB, s.f - nF, s.R && decide (2 ≤ y), y - 1, s.paths,
    s.extra ++ TP ++ TA ++ TB ++ TF ++ TR⟩
  refine ⟨s', ?_, ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · -- invariants
    refine ⟨by simp only [s', List.length_append]; omega, by simp only [s']; omega, ?_, ?_, ?_⟩
    · simp only [s']; omega
    · simp only [s']; omega
    · simp only [s']
      cases s.R <;> simp
      omega
  · -- covering
    have ht' := hrel.1 t' h
    have mem : ∀ q : Pt, q ∈ TP ∨ q ∈ TA ∨ q ∈ TB ∨ q ∈ TF ∨ q ∈ TR → q ∈ s'.extra := by
      intro q hq
      simp only [s', List.mem_append]
      rcases hq with hq | hq | hq | hq | hq <;> simp [hq]
    rcases hrel.2 t' h with hk | hp | ⟨h1', hl⟩ | ⟨h2', hR⟩ | ⟨h3', hl⟩ | ⟨h4', hl⟩
    · exact Or.inl (by simp only [s', List.mem_append]; simp [hk])
    · exact Or.inr (Or.inl hp)
    · obtain ⟨hb1, hba, -, he'⟩ := infoV20 ht' h1'
      by_cases hc : (k20.pt t').2.2 < y
      · exact Or.inr (Or.inr (Or.inl ⟨h1', by simp only [s']; omega⟩))
      · have hlt : (k20.pt t').2.1 < x := Classical.byContradiction fun hc' =>
          hne (Equiv.trans3 he he' (V1_le_V1 (by omega) (by omega)))
        refine Or.inl (mem _ (Or.inl ?_))
        rw [key20_ne4 (by omega)]
        rcases e : k20.pt t' with ⟨i, a', b'⟩
        rw [e] at h1' hl hb1 hba hc hlt
        simp only at h1' hl hb1 hba hc hlt
        subst h1'
        exact mem_tokRows.mpr ⟨rfl, by omega, by omega, hba, hlt⟩
    · obtain ⟨hx1', hb0, -, he'⟩ := infoR20 ht' h2'
      by_cases hc : 2 ≤ y
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2', by simp [s', hR, hc]⟩)))
      · have hlt : (k20.pt t').2.1 < x := Classical.byContradiction fun hc' =>
          hne (Equiv.trans3 he he' (V1_le_R (by omega) (by omega)))
        refine Or.inl (mem _ (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
        rw [key20_ne4 (by omega)]
        simp only [TR, hR, show y = 1 by omega, and_self, ite_true]
        rcases e : k20.pt t' with ⟨i, a', b'⟩
        rw [e] at h2' hx1' hb0 hlt
        exact mem_cutRay.mpr ⟨h2', hx1', hlt, hb0⟩
    · obtain ⟨hp1', hy1', -, he'⟩ := infoF3 ht' h3'
      have hkey := key20_ne4 (p := k20.pt t') (by omega)
      rcases e : k20.pt t' with ⟨i, p', y'⟩
      rw [e] at h3' hp1' hy1' he' hl hkey
      simp only at h3' hp1' hy1' he' hl
      by_cases hc : (y' ≤ s.a ∧ y' < y) ∨ (p' ≤ s.b ∧ p' < p0)
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [e]; exact h3', ?_⟩))))
        rw [e]; simp only [s']; omega
      · refine Or.inl (mem _ ?_)
        rw [e, hkey, h3']
        by_cases hA : y' ≤ s.a
        · have hlt : p' + 2 ≤ x := Classical.byContradiction fun hc' =>
            hne (Equiv.trans3 he he' (V1_le_F3 hp1' (Or.inl ⟨by omega, by omega⟩)))
          exact Or.inr (Or.inl (mem_rectK (by omega) (by omega) (by omega) (by omega)))
        · have hlt : y' < x := Classical.byContradiction fun hc' =>
            hne (Equiv.trans3 he he' (V1_le_F3 hp1' (Or.inr ⟨by omega, by omega⟩)))
          exact Or.inr (Or.inr (Or.inl (mem_rectK (by omega) (by omega) (by omega) (by omega))))
    · obtain ⟨hr1', hrp', -, he'⟩ := infoF4 ht' h4'
      by_cases hc : (key20 (k20.pt t')).2.2 < p0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h4', by simp only [s']; omega⟩))))
      · have hlt : (key20 (k20.pt t')).2.1 + 2 ≤ x := Classical.byContradiction fun hc' =>
          hne (Equiv.trans3 he he' (V1_le_F4 (by omega) hr1' (by omega) (by omega)))
        refine Or.inl (mem _ (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
        have hk1 := key20_fst (k20.pt t')
        rcases e : key20 (k20.pt t') with ⟨i, a', b'⟩
        rw [e] at hc hlt hl hr1' hrp' hk1
        simp only at hc hlt hl hr1' hrp' hk1
        rw [h4'] at hk1
        subst hk1
        exact mem_tokRows.mpr ⟨rfl, by omega, by omega, hrp', by omega⟩
  · -- the potential
    apply SB.phi_dec s s' M rfl
    show SB.FB s' (M + 1 + s'.extra.length) ≤ s.FB (M + s.extra.length)
    have hlen : s'.extra.length = s.extra.length + TP.length + TA.length + TB.length + TF.length + TR.length := by
      simp only [s', List.length_append]
    rw [hlen, hN]
    have lTP : TP.length = tsum (x - y) k := length_tokRows _ _ _ _
    have lTA : TA.length = (x - 2) * nA := length_rectK _ _ _ _ _
    have lTB : TB.length = nB * (x - 1) := length_rectK _ _ _ _ _
    have lTF : TF.length = tsum (x - 1 - p0) nF := length_tokRows _ _ _ _
    rw [lTP, lTA, lTB, lTF, hTR]
    generalize hK : tsum (x - y) k + (x - 2) * nA + nB * (x - 1) + tsum (x - 1 - p0) nF + nR * (x - 1) = K
    have hN' : M + 1 + (s.extra.length + tsum (x - y) k + (x - 2) * nA + nB * (x - 1) +
        tsum (x - 1 - p0) nF + nR * (x - 1)) = N + 1 + K := by omega
    rw [hN']
    clear hlen hN'
    -- destroyed and kept chains
    obtain ⟨DA, hDA⟩ : ∃ L : List Nat, L = chain (s.a + 3) 1 nA := ⟨_, rfl⟩
    obtain ⟨DB, hDB⟩ : ∃ L : List Nat, L = chain (s.b + 3) 1 nB := ⟨_, rfl⟩
    obtain ⟨DF, hDF⟩ : ∃ L : List Nat, L = chain (2 * s.f + 4) 2 nF := ⟨_, rfl⟩
    obtain ⟨DR, hDR⟩ : ∃ L : List Nat, L = if s.R = true ∧ y = 1 then [3] else [] := ⟨_, rfl⟩
    obtain ⟨D2, hD2⟩ : ∃ L : List Nat, L = chain (2 * s.r1) 2 k := ⟨_, rfl⟩
    obtain ⟨KA, hKA⟩ : ∃ L : List Nat, L = chain (s.a - nA + 3) 1 (s.a - nA) := ⟨_, rfl⟩
    obtain ⟨KB, hKB⟩ : ∃ L : List Nat, L = chain (s.b - nB + 3) 1 (s.b - nB) := ⟨_, rfl⟩
    obtain ⟨KF, hKF⟩ : ∃ L : List Nat, L = chain (2 * (s.f - nF) + 4) 2 (s.f - nF) := ⟨_, rfl⟩
    obtain ⟨KR, hKR⟩ : ∃ L : List Nat, L = if (s.R && decide (2 ≤ y)) = true then [3] else [] := ⟨_, rfl⟩
    have hsA : s.chA = DA ++ KA := by
      have := chain_append 1 nA (s.a - nA) (s.a + 3)
      rw [show nA + (s.a - nA) = s.a by omega, show s.a + 3 - nA * 1 = s.a - nA + 3 by omega] at this
      rw [hDA, hKA]; exact this
    have hsB : s.chB = DB ++ KB := by
      have := chain_append 1 nB (s.b - nB) (s.b + 3)
      rw [show nB + (s.b - nB) = s.b by omega, show s.b + 3 - nB * 1 = s.b - nB + 3 by omega] at this
      rw [hDB, hKB]; exact this
    have hsF : s.chF = DF ++ KF := by
      have := chain_append 2 nF (s.f - nF) (2 * s.f + 4)
      rw [show nF + (s.f - nF) = s.f by omega, show 2 * s.f + 4 - nF * 2 = 2 * (s.f - nF) + 4 by omega] at this
      rw [hDF, hKF]; exact this
    have hsR : s.chR = DR ++ KR := by
      rw [hDR, hKR]; unfold SB.chR
      by_cases hRb : s.R = true <;> by_cases hy1' : y = 1 <;> simp [hRb, hy1'] <;> omega
    have hs'A : s'.chA = KA := hKA.symm
    have hs'B : s'.chB = KB := hKB.symm
    have hs'F : s'.chF = KF := hKF.symm
    have hs'R : s'.chR = KR := hKR.symm
    have hrows : rows 1 (some s.r1) 0 = D2 ++ rows 1 (some (y - 1)) 0 := by
      rw [rows_split 1 y (some s.r1) 0 hy1 (fun h => by simp at h), hD2, hk]
      unfold drows cut
      simp only [MP.ht]
      congr 2
      · omega
      · congr 1; omega
    have hs'rows : rows 1 (some s'.r1) 0 = rows 1 (some (y - 1)) 0 := rfl
    have lDR : DR.length = nR := by rw [hDR, hnR]; split <;> rfl
    -- the gain of the destroyed rows
    have hL : ∀ o ∈ DA ++ DB ++ DF ++ DR ++ D2, o + 1 ≤ N := by
      intro o ho
      simp only [List.mem_append] at ho
      rcases ho with (((ho | ho) | ho) | ho) | ho
      · rw [hDA] at ho; have := (mem_chain ho).2; omega
      · rw [hDB] at ho; have := (mem_chain ho).2; have := pos_of_mem_chain ho; omega
      · rw [hDF] at ho; have := (mem_chain ho).2; have := pos_of_mem_chain ho; omega
      · rw [hDR] at ho; split at ho <;> simp at ho; omega
      · rw [hD2] at ho; have := (mem_chain ho).2; omega
    have hdbl := run_double _ 1 N hL
    simp only [List.length_append, gapSum_append] at hdbl
    rw [hDA, hDB, hDF, hD2, length_chain, length_chain, length_chain, length_chain, lDR] at hdbl
    rw [← hDA, ← hDB, ← hDF, ← hD2] at hdbl
    have fA := fam_gap 1 (y + 3) 1 (x - 2) 0 0 0 N nA (fun j hj => by omega)
    rw [chain_eq_len0 (A' := s.a + 3) (by omega), sumT_zero, ← hDA] at fA
    have fB := fam_gap 1 (p0 + 3) 1 (x - 1) 0 0 d N nB (fun j hj => by omega)
    rw [chain_eq_len0 (A' := s.b + 3) (by omega), sumT_zero, ← hDB] at fB
    have fF := fam_gap 1 (2 * p0 + 4) 2 (x - 1 - p0) 1 0 (1 + d) N nF (fun j hj => by omega)
    rw [chain_eq_len0 (A' := 2 * s.f + 4) (by omega), sumT_one, ← hDF] at fF
    have fP := fam_gap 1 (2 * y) 2 (x - y) 1 1 0 N k (fun j hj => by omega)
    rw [chain_eq_len0 (A' := 2 * s.r1) (by omega), sumT_one, ← hD2] at fP
    have fR : nR * (x - 1) ≤ gapSum N DR := by
      rw [hDR, hnR]; split
      · simp [gapSum]; omega
      · simp
    have hnR1 : nR ≤ 1 := by rw [hnR]; split <;> omega
    have c1 : 1 ≤ k := by omega
    have c2 : nA ≤ k := by omega
    have c3 : nB + d ≤ k := by omega
    have c4 : nF + d ≤ k := by omega
    have c5 : d ≤ 1 := by omega
    have hc := count_ineq k nA nB nF nR d c1 c2 c3 c4 hnR1 c5
    have hgain : N + 1 + K ≤ run (DA ++ DB ++ DF ++ DR ++ D2) N := by
      simp only [Nat.one_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at fA fB fF fP hdbl
      rw [Nat.mul_comm (x - 2) nA] at hK
      have e2 : 2 ^ (k + nA + nB + nF + nR) = 2 ^ (nA + nB + nF + nR + k) := by congr 1; omega
      omega
    -- the potential comparison
    unfold SB.FB
    rw [hrows, hs'rows, hsA, hsB, hsF, hsR, hs'A, hs'B, hs'F, hs'R]
    have hpref := sched4_pref DA KA DB KB DF KF DR KR N
    have hex := sched4_exch (2 * y) D2 (fun o ho => by rw [hD2] at ho; have := (mem_chain ho).1; omega) _ KA KB KF KR rfl
      (by
        intro o ho
        simp only [List.mem_append] at ho
        rcases ho with ((ho | ho) | ho) | ho
        · rw [hKA] at ho; have := (mem_chain ho).2; have := pos_of_mem_chain ho; omega
        · rw [hKB] at ho; have := (mem_chain ho).2; have := pos_of_mem_chain ho; omega
        · rw [hKF] at ho; have := (mem_chain ho).2; have := pos_of_mem_chain ho; omega
        · rw [hKR] at ho; split at ho <;> simp at ho
          rename_i hh; simp at hh; omega) (run (DA ++ DB ++ DF ++ DR) N)
    have hrun : run (DA ++ DB ++ DF ++ DR ++ D2) N = run D2 (run (DA ++ DB ++ DF ++ DR) N) := run_append _ _ _
    rw [run_append]
    refine run_mono _ (Nat.le_trans ?_ (run_mono D2 hpref))
    refine Nat.le_trans ?_ hex
    exact sched4_mono' _ _ _ _ (by omega)

/-! ## Path moves -/

theorem SB.FB_ge (s : SB) (N : Nat) :
    run (s.chA ++ s.chB ++ s.chF ++ s.chR ++ rows 1 (some s.r1) 0) N ≤ s.FB N := by
  unfold SB.FB
  have h := sched4_pref s.chA [] s.chB [] s.chF [] s.chR [] N
  simp only [List.append_nil] at h
  rw [run_append]
  exact run_mono _ (Nat.le_trans (le_sched4 [] [] [] [] _) h)

theorem stepB_path (A : Tree → Prop) (s : SB) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : RelB A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (hp : s.paths = true) (h0 : (k20.pt t).1 = 0) :
    ∃ s' : SB, s'.Ok (M + 1 + s'.extra.length) ∧ RelB (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨hq1, he, hqs, -⟩ := infoP20 hto h0
  generalize hq : (k20.pt t).2.1 = q at hq1 he hqs
  have hqM : q ≤ M := by omega
  generalize hN : M + s.extra.length = N at hok
  obtain ⟨hr1N, har, hbr, hfr, hRr⟩ := hok
  obtain ⟨nR, hnR⟩ : ∃ n, n = if s.R = true then 1 else 0 := ⟨_, rfl⟩
  let SA := rectK 3 1 (q - 3) 1 s.a
  let SB' := rectK 3 1 s.b 1 (q - 2)
  let SF := tokRows 4 (q - 2) 1 s.f
  let SR : List Pt := if s.R = true then cutRay 2 (q - 2) else []
  let SP := tokRows 1 (q - 1) 1 s.r1
  have lSR : SR.length = nR * (q - 3) := by
    simp only [SR, hnR]; split <;> simp [length_cutRay] <;> omega
  let ex := s.extra ++ cutRay 0 q ++ SA ++ SB' ++ SF ++ SR ++ SP
  refine ⟨⟨0, 0, 0, false, 0, false, ex⟩, ⟨by simp only; omega, by simp only; omega, Or.inl rfl, Or.inl rfl,
    Or.inl rfl⟩, ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => Or.inl ?_⟩, ?_⟩
  · have ht' := hrel.1 t' h
    have mem : ∀ q' : Pt, q' ∈ cutRay 0 q ∨ q' ∈ SA ∨ q' ∈ SB' ∨ q' ∈ SF ∨ q' ∈ SR ∨ q' ∈ SP → q' ∈ ex := by
      intro q' hq'
      simp only [ex, List.mem_append]
      rcases hq' with hq' | hq' | hq' | hq' | hq' | hq' <;> simp [hq']
    show key20 (k20.pt t') ∈ ex
    rcases hrel.2 t' h with hk | ⟨-, h0'⟩ | ⟨h1', hl⟩ | ⟨h2', hR⟩ | ⟨h3', hl⟩ | ⟨h4', hl⟩
    · simp only [ex, List.mem_append]; simp [hk]
    · obtain ⟨hv1', he', -, hb0⟩ := infoP20 ht' h0'
      have hlt : (k20.pt t').2.1 < q := Classical.byContradiction fun hc =>
        hne (Emb.trans he.1 (Emb.trans (emb_pth (by omega)) he'.2.1))
      refine mem _ (Or.inl ?_)
      rw [key20_ne4 (by omega)]
      rcases e : k20.pt t' with ⟨i, a', b'⟩
      rw [e] at h0' hv1' hlt hb0
      exact mem_cutRay.mpr ⟨h0', hv1', hlt, hb0⟩
    · obtain ⟨hb1, hba, -, he'⟩ := infoV20 ht' h1'
      have hlt : (k20.pt t').2.1 + 2 ≤ q := Classical.byContradiction fun hc =>
        hne (Emb.trans he.1 (Emb.trans (P_le_V1 (by omega) (by omega)) he'.2.1))
      refine mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
      rw [key20_ne4 (by omega)]
      rcases e : k20.pt t' with ⟨i, a', b'⟩
      rw [e] at h1' hl hb1 hba hlt
      simp only at h1' hl hb1 hba hlt
      subst h1'
      exact mem_tokRows.mpr ⟨rfl, by omega, by omega, hba, by omega⟩
    · obtain ⟨hx1', hb0, -, he'⟩ := infoR20 ht' h2'
      have hlt : (k20.pt t').2.1 + 3 ≤ q := Classical.byContradiction fun hc =>
        hne (Emb.trans he.1 (Emb.trans (P_le_R hx1' (by omega)) he'.2.1))
      refine mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      rw [key20_ne4 (by omega)]
      simp only [SR, hR, ite_true]
      rcases e : k20.pt t' with ⟨i, a', b'⟩
      rw [e] at h2' hx1' hb0 hlt
      simp only at h2' hx1' hb0 hlt
      exact mem_cutRay.mpr ⟨h2', hx1', by omega, hb0⟩
    · obtain ⟨hp1', hy1', -, he'⟩ := infoF3 ht' h3'
      rw [key20_ne4 (by omega)]
      rcases e : k20.pt t' with ⟨i, p', y'⟩
      rw [e] at h3' hp1' hy1' he' hl
      simp only at h3' hp1' hy1' he' hl
      subst h3'
      by_cases hA : y' ≤ s.a
      · have hlt : p' + 3 ≤ q := Classical.byContradiction fun hc =>
          hne (Emb.trans he.1 (Emb.trans (P_le_F3 hp1' hy1' (Or.inl (by omega))) he'.2.1))
        exact mem _ (Or.inr (Or.inl (mem_rectK (by omega) (by omega) (by omega) (by omega))))
      · have hlt : y' + 2 ≤ q := Classical.byContradiction fun hc =>
          hne (Emb.trans he.1 (Emb.trans (P_le_F3 hp1' hy1' (Or.inr (by omega))) he'.2.1))
        exact mem _ (Or.inr (Or.inr (Or.inl (mem_rectK (by omega) (by omega) (by omega) (by omega)))))
    · obtain ⟨hr1', hrp', -, he'⟩ := infoF4 ht' h4'
      have hlt : (key20 (k20.pt t')).2.1 + 3 ≤ q := Classical.byContradiction fun hc =>
        hne (Emb.trans he.1 (Emb.trans (P_le_F4 (by omega) (by omega)) he'.2.1))
      refine mem _ (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      have hk1 := key20_fst (k20.pt t')
      rcases e : key20 (k20.pt t') with ⟨i, a', b'⟩
      rw [e] at hlt hl hr1' hrp' hk1
      simp only at hlt hl hr1' hrp' hk1
      rw [h4'] at hk1
      subst hk1
      exact mem_tokRows.mpr ⟨rfl, by omega, by omega, hrp', by omega⟩
  · -- payment
    have hS : ∀ Z, SB.FB ⟨0, 0, 0, false, 0, false, ex⟩ Z = Z := fun Z => by
      unfold SB.FB SB.chA SB.chB SB.chF SB.chR
      simp only [chain, Bool.false_eq_true, ite_false]
      rw [sched4]; simp [rows, chain, run, MP.ht]
    have e1 : SB.phi ⟨0, 0, 0, false, 0, false, ex⟩ (M + 1) = ex.length := by
      simp only [SB.phi, hS, Bool.false_eq_true, ite_false, Nat.one_mul]; omega
    have e2 : s.phi M = 2 * s.FB N - M := by simp [SB.phi, hp, hN]
    rw [e1, e2]
    have lex : ex.length = s.extra.length + (q - 1) + (q - 3) * s.a + s.b * (q - 2) + tsum (q - 3) s.f +
        nR * (q - 3) + tsum (q - 2) s.r1 := by
      simp only [ex, List.length_append, length_cutRay, SA, SB', SF, SP, length_rectK, length_tokRows, lSR]
      rw [show q - 2 - 1 = q - 3 by omega, show q - 1 - 1 = q - 2 by omega]
    rw [lex]
    -- lower bound of the potential
    have hge := s.FB_ge N
    have hLe : ∀ o ∈ s.chA ++ s.chB ++ s.chF ++ s.chR ++ rows 1 (some s.r1) 0, o + 1 ≤ N := by
      intro o ho
      simp only [List.mem_append, SB.chA, SB.chB, SB.chF, SB.chR, rows, MP.ht] at ho
      rcases ho with ((((ho | ho) | ho) | ho) | ho)
      · have := (mem_chain ho).2; omega
      · have := (mem_chain ho).2; have := pos_of_mem_chain ho; omega
      · have := (mem_chain ho).2; have := pos_of_mem_chain ho; omega
      · split at ho <;> simp at ho; omega
      · have := (mem_chain ho).2; omega
    have hdbl := run_double _ 1 N hLe
    have lR : s.chR.length = nR := by simp only [SB.chR, hnR]; split <;> rfl
    simp only [List.length_append, gapSum_append, SB.chA, SB.chB, SB.chF, length_chain, rows, MP.ht] at hdbl
    rw [show (SB.chR s).length = nR from lR] at hdbl
    have fA := fam_gap 2 4 1 (q - 3) 0 0 0 N s.a (fun j hj => by omega)
    rw [chain_eq_len0 (A' := s.a + 3) (by omega), sumT_zero] at fA
    have fB := fam_gap 2 4 1 (q - 2) 0 0 0 N s.b (fun j hj => by omega)
    rw [chain_eq_len0 (A' := s.b + 3) (by omega), sumT_zero] at fB
    have fF := fam_gap 2 6 2 (q - 3) 1 0 1 N s.f (fun j hj => by omega)
    rw [chain_eq_len0 (A' := 2 * s.f + 4) (by omega), sumT_one] at fF
    have fP := fam_gap 2 2 2 (q - 2) 1 0 0 N s.r1 (fun j hj => by omega)
    rw [chain_eq_len0 (A' := 1 + 2 * s.r1 - 1) (by omega), sumT_one] at fP
    have fR : nR * (q - 3) ≤ 2 * gapSum N s.chR := by
      simp only [SB.chR, hnR]; split
      · simp [gapSum]; omega
      · simp
    have hc := path_count s.r1 s.a s.b s.f nR har (by omega) (by omega) (by rw [hnR]; split <;> omega)
    have e3 : 2 ^ (s.a + s.b + s.f + nR + s.r1) = 2 ^ (s.a + s.b + s.f + nR + s.r1) := rfl
    simp only [Nat.one_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at fA fB fF fP hdbl
    simp only [SB.chA, SB.chB, SB.chF, rows, MP.ht] at hge
    have hcomm : (q - 3) * s.a = s.a * (q - 3) := Nat.mul_comm _ _
    omega

theorem stepB (A : Tree → Prop) (s : SB) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : RelB A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) :
    ∃ s' : SB, s'.Ok (M + 1 + s'.extra.length) ∧ RelB (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  rcases hrel.2 t ht with hx | ⟨hp, h0⟩ | ⟨h1, hl⟩ | ⟨h2, hR⟩ | ⟨h3, hl⟩ | ⟨h4, hl⟩
  · exact stepB_tok A s M hok hrel t ht hx
  · exact stepB_path A s M hM hok hrel t ht hsz hp h0
  · exact stepB_plane A s M hM hok hrel t ht hsz h1 hl
  · exact stepB_R A s M hM hok hrel t ht hsz h2 hR
  · rcases hl with hl | hl
    · exact stepB_A A s M hM hok hrel t ht hsz h3 hl
    · exact stepB_B A s M hM hok hrel t ht hsz h3 hl
  · exact stepB_F A s M hM hok hrel t ht hsz h4 hl

/-- Stage B bounds the rest of any continuation, from any index on. -/
theorem boundB (seq : List Tree) (h : Continues o20 seq) : ∀ n k (s : SB), seq.length - k = n → 3 ≤ k →
    s.Ok (k + 4 + s.extra.length) → RelB (AliveAt o20 seq k) s → seq.length - k ≤ s.phi (k + 4) := by
  intro n
  induction n with
  | zero => intro k s hn _ _ _; omega
  | succ n ih =>
    intro k s hn hk hok hrel
    have hks : k < seq.length := by omega
    have hA : AliveAt o20 seq k seq[k] :=
      ⟨fun x hx => h.2.2 x hx k hks hk, fun j hj h3 hjk => h.2.1 j k hjk hks h3⟩
    have hsz : seq[k].size ≤ k + 4 := h.1 k hks hk
    obtain ⟨s', hok', hrel', hphi⟩ := stepB (AliveAt o20 seq k) s (k + 4) (by omega) hok hrel seq[k] hA hsz
    have hrel'' : RelB (AliveAt o20 seq (k + 1)) s' :=
      ⟨fun t ht => ht.1, fun t ht => hrel'.2 t ⟨⟨ht.1, fun j hj h3 hjk => ht.2 j hj h3 (by omega)⟩,
        ht.2 k hks hk (by omega)⟩⟩
    have e : k + 4 + 1 = k + 1 + 4 := by omega
    rw [e] at hphi hok'
    have := ih (k + 1) s' (by omega) (by omega) hok' hrel''
    omega
