import TreeCert.Op17

/-!
# Opening #19 (`(()()())`, `(((()())))`, `((((()))()))`): plane 1, a 3-row strip, 9 tokens, the paths

The strip rows are the rays `R_b(a)` (`b = 1, 2, 3`, offsets `3 + b`): a root with a leg of `a` vertices
and a child branching into two short legs. Potential: the strip rows first (top row first), then
plane 1, then the paths. A plane-1 tree in rows 1 and 2 kills every strip tree with a longer leg.
-/

open Tree Phase MP

def o19 : List Tree := openings97.getD 19 []

def sh7 : Shape := .bin (.bin .leaf .leaf) (.bin .leaf .leaf)
def sh5 : Shape := .bin (.bin .leaf .leaf) .leaf

def B19 : List Box :=
  [⟨.leaf, [0], [0]⟩, ⟨.bin .leaf .leaf, [0, 0, 0], [1, 2]⟩,
    ⟨.bin .leaf .leaf, [1, 0, 0], []⟩, ⟨.bin .leaf .leaf, [1, 1, 0], []⟩, ⟨.bin .leaf .leaf, [1, 1, 1], []⟩,
    ⟨sh5, [0, 0, 0, 0, 0], [4]⟩, ⟨sh5, [0, 0, 1, 0, 0], [4]⟩, ⟨sh5, [0, 0, 1, 1, 0], [4]⟩,
    ⟨sh7, [0, 0, 0, 0, 0, 0, 0], []⟩, ⟨sh7, [0, 0, 1, 0, 0, 0, 0], []⟩, ⟨sh7, [0, 0, 1, 0, 0, 1, 0], []⟩,
    ⟨sh7, [0, 0, 1, 1, 0, 0, 0], []⟩, ⟨sh7, [0, 0, 1, 1, 0, 1, 0], []⟩, ⟨sh7, [0, 0, 1, 1, 0, 1, 1], []⟩]

theorem hB19 : pruneBoxes (genBoxes o19 6 7) = B19 := by native_decide
theorem hT19 : T1s ∈ o19 := by native_decide
theorem hdead19 : deadAt o19 7 = true := by native_decide
theorem hcov19 : skelCovered o19 6 7 B19 = true := by native_decide
theorem hwf19 : B19.all (Box.wf 6) = true := by native_decide

noncomputable def m19 : Model o19 := skelModel o19 hT19 6 7 (by decide) B19 hdead19 hcov19 hwf19

def tokIdx19 : List Nat := [2, 3, 4, 8, 9, 10, 11, 12, 13]

/-- Strip row `b` (`b = 1, 2, 3`) at leg length `a`. -/
def Rb (b a : Nat) : Tree := build sh5 [0, 0, (if 2 ≤ b then 1 else 0), (if 3 ≤ b then 1 else 0), a - 1]

theorem Rb_eq (b a : Nat) :
    Rb b a = node [node [pth (if 2 ≤ b then 1 else 0), pth (if 3 ≤ b then 1 else 0)], pth (a - 1)] := by
  unfold Rb sh5
  generalize (if 2 ≤ b then 1 else 0) = l1
  generalize (if 3 ≤ b then 1 else 0) = l2
  rw [show [0, 0, l1, l2, a - 1] = 0 :: ([0, l1, l2] ++ [a - 1]) from rfl, build_bin _ _ _ _ _ rfl,
    show [0, l1, l2] = 0 :: ([l1] ++ [l2]) from rfl, build_bin _ _ _ _ _ rfl]
  simp [build, chainU, chainU_leaf]

theorem info19 {t : Tree} (ht : Alive o19 t) :
    ((m19.pt t).1 = 0 ∧ 1 ≤ (m19.pt t).2.1 ∧ Equiv t (pth ((m19.pt t).2.1 - 1)) ∧ t.size = (m19.pt t).2.1 ∧
      (m19.pt t).2.2 = 0) ∨
    ((m19.pt t).1 = 1 ∧ 1 ≤ (m19.pt t).2.2 ∧ (m19.pt t).2.2 ≤ (m19.pt t).2.1 ∧
      t.size = 1 + (m19.pt t).2.1 + (m19.pt t).2.2 ∧ Equiv t (V3 1 (m19.pt t).2.1 (m19.pt t).2.2)) ∨
    ((m19.pt t).1 ∈ tokIdx19 ∧ (m19.pt t).2.1 = 0 ∧ (m19.pt t).2.2 = 0) ∨
    (5 ≤ (m19.pt t).1 ∧ (m19.pt t).1 ≤ 7 ∧ 1 ≤ (m19.pt t).2.1 ∧ (m19.pt t).2.2 = 0 ∧
      t.size = (m19.pt t).1 - 1 + (m19.pt t).2.1 ∧ Equiv t (Rb ((m19.pt t).1 - 4) (m19.pt t).2.1)) := by
  obtain ⟨b, k, s, ks, h⟩ := skInfo hT19 (by decide : 1 ≤ 7) hdead19 hcov19 hwf19 ht
  have hin := m19.in_fam t ht
  have hpt : m19.pt t = skPt 6 B19 t := rfl
  have hk14 : k < 14 := h.hk
  have hb := h.hb
  rw [hpt] at hin ⊢
  have hfst := skPt_fst h
  have hfam : m19.fams.getD (skPt 6 B19 t).1 dfltFam = b.fspec := by
    show (B19.map Box.fspec).getD _ dfltFam = _
    rw [hfst, fams_getD h.hk, hb]
  rw [hfam] at hin
  -- tokens
  have htok : k ∈ tokIdx19 → ((skPt 6 B19 t).1 ∈ tokIdx19 ∧ (skPt 6 B19 t).2.1 = 0 ∧ (skPt 6 B19 t).2.2 = 0) := by
    intro hkt
    simp only [tokIdx19, List.mem_cons, List.mem_nil_iff, or_false] at hkt
    rcases hkt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · have hbf : b.fspec = ⟨.tok 1, 0⟩ := by rw [← hb]; rfl
      rw [hbf] at hin
      simp only [InFam] at hin
      exact ⟨by rw [hfst]; decide, by omega, hin.2⟩
  have hcases : k = 0 ∨ k = 1 ∨ k ∈ tokIdx19 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    simp only [tokIdx19, List.mem_cons, List.mem_nil_iff, or_false]; omega
  rcases hcases with rfl | rfl | hkt | rfl | rfl | rfl
  · left
    have hp := skel_path_info (C := 6) (boxes := B19) (pk := 0) (by decide) rfl rfl h hfst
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
  · exact Or.inr (Or.inr (Or.inl (htok hkt)))
  all_goals
    right; right; right
    obtain ⟨l1, l2, hbv⟩ : ∃ l1 l2, b = ⟨sh5, [0, 0, l1, l2, 0], [4]⟩ := ⟨_, _, by rw [← hb]; rfl⟩
    have hl : b.base = (B19[(skPt 6 B19 t).1]?.getD dummyBox).base := by
      rw [hfst, ← hb]; rfl
    subst hbv
    have hsh := h.shape
    simp only at hsh
    subst hsh
    have hlen := h.len
    obtain ⟨k0, k1, k2, k3, k4, rfl⟩ : ∃ k0 k1 k2 k3 k4, ks = [k0, k1, k2, k3, k4] := by
      match ks, hlen with | [k0, k1, k2, k3, k4], _ => exact ⟨k0, k1, k2, k3, k4, rfl⟩
    have h0 := h.agree 0 (by simp)
    have h1 := h.agree 1 (by simp)
    have h2 := h.agree 2 (by simp)
    have h3 := h.agree 3 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
    subst h0 h1 h2 h3
    have hp := skPt_eq h
    simp only at hp
    rw [hp] at hin hfst hl ⊢
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hin ⊢
    simp only [Box.fspec, Box.off, InFam, List.length_cons, List.length_nil, Shape.nv, sh5,
      List.sum_cons, List.sum_nil] at hin
    simp only [hfst] at hl
    simp [B19] at hl
    obtain ⟨rfl, rfl⟩ := hl
    refine ⟨by omega, by omega, by omega, trivial, by omega, ?_⟩
    have he := h.equiv
    unfold Rb
    simp only [show k4 + 1 - 1 = k4 by omega]
    exact he

theorem Rb_le {b b' a a' : Nat} (hb : b ≤ b') (ha : a ≤ a') : Emb (Rb b a) (Rb b' a') := by
  unfold Rb
  refine emb_build _ ⟨rfl, fun i => ?_⟩
  match i with
  | 0 | 1 => simp
  | 2 => simp only [List.getD_cons_succ, List.getD_cons_zero]; split <;> split <;> omega
  | 3 => simp only [List.getD_cons_succ, List.getD_cons_zero]; split <;> split <;> omega
  | 4 => simp; omega
  | i + 5 => simp

/-- A plane-1 tree in rows 1, 2 sits in every strip tree with a leg at least as long. -/
theorem V1_le_Rb {x y b a : Nat} (hy : y ≤ 2) (hx : x ≤ a) : Emb (V3 1 x y) (Rb b a) := by
  rw [V3_eq, Rb_eq]
  simp only [Nat.sub_self, chainU]
  refine Emb.root (as := [pth (x - 1), pth (y - 1)]) (bs := [_, pth (a - 1)])
    (fun i => ⟨1 - i.val, by have := i.isLt; simp only [List.length_cons, List.length_nil] at this ⊢; omega⟩)
    (fun i j hij => by
      have hi := i.isLt; have hj := j.isLt
      simp only [List.length_cons, List.length_nil] at hi hj
      apply Fin.ext; have := congrArg Fin.val hij; simp only at this; omega) fun i => ?_
  match i with
  | ⟨0, _⟩ => exact emb_pth (by omega)
  | ⟨1, _⟩ =>
    show Emb (pth (y - 1)) _
    rcases (by omega : y - 1 = 0 ∨ y - 1 = 1) with e | e
    · rw [e]; exact Emb.leaf_emb _
    · rw [e]; exact emb_pth_left (Emb.leaf_emb _)

theorem pth_le_Rb {v b a : Nat} (hv : v ≤ a + 1) (ha : 1 ≤ a) : Emb (pth (v - 1)) (Rb b a) := by
  rw [Rb_eq]
  refine Emb.trans (emb_pth (k' := a) (by omega)) ?_
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  rw [show c + 1 - 1 = c by omega]
  exact emb_pth_right (Emb.refl _)

theorem pth_le_V1 {v a b : Nat} (hv : v ≤ 1 + a) (ha : 1 ≤ a) : Emb (pth (v - 1)) (V3 1 a b) := by
  have hr := emb_pth_root (.bin .leaf .leaf) [1 - 1, a - 1, b - 1] rfl 1 (by decide) (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hr
  exact Emb.trans (emb_pth (by omega)) hr

/-! ## The relaxed game of #19 -/

def sph (h : Nat) : List Nat := chain (3 + h) 1 h

theorem strip_pay {h w N : Nat} (hh : h ≤ 3) (hN : 7 ≤ N) (hw : w + 2 ≤ N) :
    h * w ≤ 2 * (run (sph h) N - N) := by
  rcases (by omega : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3) with rfl | rfl | rfl | rfl <;>
    simp [sph, chain, run, g] <;> omega

theorem sph_le {h N : Nat} (hh : h ≤ 3) (hN : 6 ≤ N) : ∀ o ∈ sph h, o ≤ N := by
  intro o ho
  have := (mem_chain ho).2
  omega

structure SS where
  h : Nat
  r1 : Option Nat
  paths : Bool
  extra : List Pt

namespace SS

def F (s : SS) (N : Nat) : Nat := (if s.paths then 2 else 1) * fin [(1, s.r1)] (run (sph s.h) N)

def phi (s : SS) (M : Nat) : Nat := s.F (M + s.extra.length) - M

def Live (s : SS) (p : Pt) : Prop :=
  p ∈ s.extra ∨ (s.paths = true ∧ p.1 = 0) ∨ (p.1 = 1 ∧ MS.alive s.r1 p.2.2) ∨ (5 ≤ p.1 ∧ p.1 ≤ 4 + s.h)

def Ok (s : SS) (N : Nat) : Prop := SOK 1 N s.r1 ∧ s.h ≤ 3

theorem le_F (s : SS) (N : Nat) : N ≤ s.F N := by
  unfold F
  have := le_fin [(1, s.r1)] (run (sph s.h) N)
  have := le_run (sph s.h) N
  split <;> omega

end SS

def Rel19 (A : Tree → Prop) (s : SS) : Prop := (∀ t, A t → Alive o19 t) ∧ ∀ t, A t → s.Live (m19.pt t)

theorem step19_tok (A : Tree → Prop) (s : SS) (M : Nat) (hok : s.Ok (M + s.extra.length)) (hrel : Rel19 A s)
    (t : Tree) (ht : A t) (hx : m19.pt t ∈ s.extra) :
    ∃ s' : SS, s'.Ok (M + 1 + s'.extra.length) ∧ Rel19 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hlen := List.length_erase_of_mem hx
  have hpos : 0 < s.extra.length := List.length_pos_of_mem hx
  have eN : M + 1 + (s.extra.erase (m19.pt t)).length = M + s.extra.length := by omega
  refine ⟨{ s with extra := s.extra.erase (m19.pt t) }, ?_, ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · show SS.Ok _ (M + 1 + (s.extra.erase (m19.pt t)).length)
    rw [eN]; exact hok
  · rcases hrel.2 t' h with hx' | hp | hpl | hry
    · left
      show m19.pt t' ∈ s.extra.erase (m19.pt t)
      by_cases he : m19.pt t' = m19.pt t
      · exact absurd (m19.ord t t' (hrel.1 t ht) (hrel.1 t' h) (by rw [he]) (by rw [he]; exact ptle_refl _ _)) hne
      · exact (List.mem_erase_of_ne he).mpr hx'
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hpl))
    · exact Or.inr (Or.inr (Or.inr hry))
  · show SS.F _ (M + 1 + (s.extra.erase (m19.pt t)).length) - (M + 1) + 1 ≤ SS.F s (M + s.extra.length) - M
    rw [eN]
    have : SS.F { s with extra := s.extra.erase (m19.pt t) } = s.F := rfl
    rw [this]
    have := s.le_F (M + s.extra.length)
    omega

/-- Strip trees of rows `b, …, h` with leg below `a`. -/
def stripToks (b h a : Nat) : List Pt := (List.range (h + 1 - b)).flatMap fun i => cutRay (4 + b + i) a

theorem length_stripToks (b h a : Nat) : (stripToks b h a).length = (h + 1 - b) * (a - 1) := by
  unfold stripToks
  generalize h + 1 - b = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [length_cutRay, Nat.succ_mul]

theorem mem_stripToks {b h a k a' : Nat} (hk1 : 4 + b ≤ k) (hk2 : k ≤ 4 + h) (ha1 : 1 ≤ a') (ha : a' < a) :
    (k, a', 0) ∈ stripToks b h a := by
  unfold stripToks
  exact List.mem_flatMap.mpr ⟨k - 4 - b, List.mem_range.mpr (by omega),
    mem_cutRay.mpr ⟨by omega, ha1, ha, rfl⟩⟩

theorem step19_strip (A : Tree → Prop) (s : SS) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel19 A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (hk5 : 5 ≤ (m19.pt t).1)
    (hkh : (m19.pt t).1 ≤ 4 + s.h) :
    ∃ s' : SS, s'.Ok (M + 1 + s'.extra.length) ∧ Rel19 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨-, hk7, ha1, hb0, hts, he⟩ : 5 ≤ (m19.pt t).1 ∧ (m19.pt t).1 ≤ 7 ∧ 1 ≤ (m19.pt t).2.1 ∧
      (m19.pt t).2.2 = 0 ∧ t.size = (m19.pt t).1 - 1 + (m19.pt t).2.1 ∧
      Equiv t (Rb ((m19.pt t).1 - 4) (m19.pt t).2.1) := by
    rcases info19 hto with h | h | h | h
    · omega
    · omega
    · have hm := h.1; have := hok.2; simp only [tokIdx19, List.mem_cons, List.mem_nil_iff, or_false] at hm; omega
    · exact h
  generalize hk : (m19.pt t).1 = k at hk5 hkh hk7 hts he
  generalize ha : (m19.pt t).2.1 = a at ha1 hts he
  generalize hN : M + s.extra.length = N at hok
  have hh3 := hok.2
  refine ⟨⟨k - 5, s.r1, s.paths, s.extra ++ stripToks (k - 4) s.h a⟩, ?_,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
  · refine ⟨SOK.mono hok.1 (by simp only [List.length_append]; omega), show k - 5 ≤ 3 by omega⟩
  · have ht' := hrel.1 t' h
    rcases hrel.2 t' h with hx' | hp | hpl | ⟨hk5', hkh'⟩
    · exact Or.inl (List.mem_append_left _ hx')
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hpl))
    · obtain ⟨-, hk7', ha1', hb0', -, he'⟩ : 5 ≤ (m19.pt t').1 ∧ (m19.pt t').1 ≤ 7 ∧ 1 ≤ (m19.pt t').2.1 ∧
          (m19.pt t').2.2 = 0 ∧ t'.size = (m19.pt t').1 - 1 + (m19.pt t').2.1 ∧
          Equiv t' (Rb ((m19.pt t').1 - 4) (m19.pt t').2.1) := by
        rcases info19 ht' with h | h | h | h
        · omega
        · omega
        · have hm := h.1; simp only [tokIdx19, List.mem_cons, List.mem_nil_iff, or_false] at hm; omega
        · exact h
      by_cases hlow : (m19.pt t').1 < k
      · exact Or.inr (Or.inr (Or.inr ⟨hk5', by simp only; omega⟩))
      · have hlt : (m19.pt t').2.1 < a := Classical.byContradiction fun hc =>
          hne (Equiv.trans3 he he' (Rb_le (by omega) (by omega)))
        refine Or.inl (List.mem_append_right _ ?_)
        rcases e : m19.pt t' with ⟨k', a', b'⟩
        rw [e] at hk5' hkh' hlow ha1' hb0' hlt
        simp only at hb0'
        subst hb0'
        exact mem_stripToks (by omega) hkh' ha1' hlt
  · -- the removed strip rows pay
    show SS.F _ (M + 1 + (s.extra ++ stripToks (k - 4) s.h a).length) - (M + 1) + 1 ≤ SS.F s (M + s.extra.length) - M
    rw [List.length_append, length_stripToks, hN]
    have hsplit : sph s.h = chain (3 + s.h) 1 (s.h + 1 - (k - 4)) ++ sph (k - 5) := by
      unfold sph
      rw [show s.h = (s.h + 1 - (k - 4)) + (k - 5) by omega, chain_append]
      congr 2 <;> omega
    have hq := Phase.quad_rows_move (3 + s.h) (s.h + 1 - (k - 4)) N (a - 1) (by omega) (by omega) (by omega)
      (by omega)
    have hm : run (sph (k - 5)) (M + 1 + (s.extra.length + (s.h + 1 - (k - 4)) * (a - 1))) ≤ run (sph s.h) N := by
      rw [hsplit, run_append]
      exact run_mono _ (by omega)
    have hF := fin_mono [(1, s.r1)] hm
    unfold SS.F
    simp only
    have := le_fin [(1, s.r1)] (run (sph (k - 5)) (M + 1 + (s.extra.length + (s.h + 1 - (k - 4)) * (a - 1))))
    have := le_run (sph (k - 5)) (M + 1 + (s.extra.length + (s.h + 1 - (k - 4)) * (a - 1)))
    split <;> omega

theorem info19_path {t : Tree} (ht : Alive o19 t) (h0 : (m19.pt t).1 = 0) :
    1 ≤ (m19.pt t).2.1 ∧ Equiv t (pth ((m19.pt t).2.1 - 1)) ∧ t.size = (m19.pt t).2.1 ∧ (m19.pt t).2.2 = 0 := by
  rcases info19 ht with h | h | h | h
  · exact h.2
  · omega
  · have hm := h.1; rw [h0] at hm; simp [tokIdx19] at hm
  · omega

theorem info19_plane {t : Tree} (ht : Alive o19 t) (h1 : (m19.pt t).1 = 1) :
    1 ≤ (m19.pt t).2.2 ∧ (m19.pt t).2.2 ≤ (m19.pt t).2.1 ∧ t.size = 1 + (m19.pt t).2.1 + (m19.pt t).2.2 ∧
      Equiv t (V3 1 (m19.pt t).2.1 (m19.pt t).2.2) := by
  rcases info19 ht with h | h | h | h
  · omega
  · exact h.2
  · have hm := h.1; rw [h1] at hm; simp [tokIdx19] at hm
  · omega

theorem info19_strip {t : Tree} (ht : Alive o19 t) (h5 : 5 ≤ (m19.pt t).1) (h7 : (m19.pt t).1 ≤ 7) :
    1 ≤ (m19.pt t).2.1 ∧ (m19.pt t).2.2 = 0 ∧ t.size = (m19.pt t).1 - 1 + (m19.pt t).2.1 ∧
      Equiv t (Rb ((m19.pt t).1 - 4) (m19.pt t).2.1) := by
  rcases info19 ht with h | h | h | h
  · omega
  · omega
  · have hm := h.1; simp only [tokIdx19, List.mem_cons, List.mem_nil_iff, or_false] at hm; omega
  · exact h.2.2

theorem step19_path (A : Tree → Prop) (s : SS) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel19 A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (hp : s.paths = true)
    (h0 : (m19.pt t).1 = 0) :
    ∃ s' : SS, s'.Ok (M + 1 + s'.extra.length) ∧ Rel19 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨hv1, he, hvs, -⟩ := info19_path hto h0
  generalize hv : (m19.pt t).2.1 = v at hv1 he hvs
  have hvM : v ≤ M := by omega
  have hh3 := hok.2
  refine ⟨⟨0, some 0, false, s.extra ++ cutRay 0 v ++ tokRows 1 (v - 1) 1 (nP (v - 1) s.r1) ++
      stripToks 1 s.h (v - 1)⟩, ⟨by simp only [SOK]; omega, by simp only; omega⟩,
    ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => Or.inl ?_⟩, ?_⟩
  · have ht' := hrel.1 t' h
    rcases hrel.2 t' h with hx | ⟨-, h0'⟩ | ⟨h1', hal⟩ | ⟨hk5, hkh⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
    · obtain ⟨hv1', he', -, hb0⟩ := info19_path ht' h0'
      have hlt : (m19.pt t').2.1 < v := Classical.byContradiction fun hc =>
        hne (Emb.trans he.1 (Emb.trans (emb_pth (by omega)) he'.2.1))
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      rcases e : m19.pt t' with ⟨i', a', b'⟩
      rw [e] at h0' hv1' hlt hb0
      exact mem_cutRay.mpr ⟨h0', hv1', hlt, hb0⟩
    · obtain ⟨hb1, hba, -, he'⟩ := info19_plane ht' h1'
      have hlt : (m19.pt t').2.1 + 1 < v := Classical.byContradiction fun hc =>
        hne (Emb.trans he.1 (Emb.trans (pth_le_V1 (by omega) (by omega)) he'.2.1))
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rcases e : m19.pt t' with ⟨k', a', b'⟩
      rw [e] at h1' hal hb1 hba hlt
      simp only at h1' hal hb1 hba hlt
      subst h1'
      rw [mem_tokRows]
      cases er : s.r1 with
      | none => simp only [nP]; exact ⟨trivial, by omega, by omega, hba, by omega⟩
      | some r =>
        rw [er] at hal; simp only [MS.alive] at hal
        simp only [nP]; exact ⟨trivial, by omega, by omega, hba, by omega⟩
    · obtain ⟨ha1', hb0', -, he'⟩ := info19_strip ht' hk5 (by omega)
      have hlt : (m19.pt t').2.1 + 1 < v := Classical.byContradiction fun hc =>
        hne (Emb.trans he.1 (Emb.trans (pth_le_Rb (by omega) ha1') he'.2.1))
      refine List.mem_append_right _ ?_
      rcases e : m19.pt t' with ⟨k', a', b'⟩
      rw [e] at hk5 hkh ha1' hb0' hlt
      simp only at hb0' hlt ha1' hk5 hkh
      subst hb0'
      exact mem_stripToks (by omega) hkh ha1' (by omega)
  · obtain ⟨h1, -⟩ := hok
    generalize hN : M + s.extra.length = N at h1
    have hvN : v ≤ N := by omega
    have s1 := surv_plane 1 v N s.r1 (by decide) (by omega) hvN h1
    have hZ : N ≤ run (sph s.h) N := le_run _ N
    have g1 := gain_rows_mono 1 s.r1 hZ
    have sp := strip_pay (w := v - 2) hh3 (by omega : 7 ≤ N) (by omega)
    have e1 : SS.phi ⟨0, some 0, false, s.extra ++ cutRay 0 v ++ tokRows 1 (v - 1) 1 (nP (v - 1) s.r1) ++
        stripToks 1 s.h (v - 1)⟩ (M + 1) =
        s.extra.length + (v - 1) + tsum (v - 1 - 1) (nP (v - 1) s.r1) + s.h * (v - 2) := by
      have h0f : ∀ Z, fin [(1, some 0)] (run (sph 0) Z) = Z := fun Z => rfl
      simp only [SS.phi, SS.F, h0f, Bool.false_eq_true, ite_false, Nat.one_mul,
        List.length_append, length_cutRay, length_tokRows, length_stripToks]
      rw [show s.h + 1 - 1 = s.h by omega, show v - 1 - 1 = v - 2 by omega]
      omega
    have e2 : s.phi M = 2 * fin [(1, s.r1)] (run (sph s.h) N) - M := by simp [SS.phi, SS.F, hp, hN]
    rw [e1, e2]
    have hf : fin [(1, s.r1)] (run (sph s.h) N) = run (rows 1 s.r1 (run (sph s.h) N)) (run (sph s.h) N) := rfl
    rw [hf]
    have := le_run (rows 1 s.r1 (run (sph s.h) N)) (run (sph s.h) N)
    omega

theorem length_tokRows_nT (x y : Nat) (r : Option Nat) : (tokRows 1 x y (nT x y r)).length = tok x y r := by
  rw [length_tokRows]; cases r <;> rfl

theorem plast' (s x y N : Nat) (r : Option Nat) (hy : 1 ≤ y) (hxy : y ≤ x) (hlegal : s + x + y ≤ N)
    (hok : SOK s N r) (hal : MS.alive r y) : N + 1 + tok x y r ≤ run (drows s y r N) N := by
  cases r with
  | none => exact plast s x y N none hy hxy hlegal hok trivial
  | some r => exact plast s x y N (some r) hy hxy hlegal hok hal

theorem step19_plane (A : Tree → Prop) (s : SS) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel19 A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) (h1 : (m19.pt t).1 = 1)
    (hal : MS.alive s.r1 (m19.pt t).2.2) :
    ∃ s' : SS, s'.Ok (M + 1 + s'.extra.length) ∧ Rel19 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hrel.1 t ht
  obtain ⟨hy, hxy, hts, he⟩ := info19_plane hto h1
  generalize hx : (m19.pt t).2.1 = x at hxy hts he
  generalize hyy : (m19.pt t).2.2 = y at hy hxy hts hal he
  generalize hN : M + s.extra.length = N at hok
  obtain ⟨hok1, hh3⟩ := hok
  have hlegal : 1 + x + y ≤ N := by omega
  -- the plane-1 trees left by the move
  have cover_plane : ∀ t', A t' → ¬ Emb t t' → (m19.pt t').1 = 1 → MS.alive s.r1 (m19.pt t').2.2 →
      MS.alive (cut y s.r1) (m19.pt t').2.2 ∨ m19.pt t' ∈ tokRows 1 x y (nT x y s.r1) := by
    intro t' h hne h1' hal'
    obtain ⟨hb1, hba, -, he'⟩ := info19_plane (hrel.1 t' h) h1'
    by_cases hby : (m19.pt t').2.2 < y
    · exact Or.inl (alive_cut hal' hby)
    · right
      have hax : (m19.pt t').2.1 < x := Classical.byContradiction fun hc =>
        hne (Equiv.trans3 he he' (emb_build _ ⟨rfl, fun i => by
          match i with
          | 0 => simp
          | 1 => simp; omega
          | 2 => simp; omega
          | i + 3 => simp⟩))
      rcases e : m19.pt t' with ⟨k', a', b'⟩
      rw [e] at h1' hal' hb1 hba hax hby
      simp only at h1' hal' hb1 hba hax hby
      subst h1'
      rw [mem_tokRows]
      cases er : s.r1 with
      | none => simp only [nT]; exact ⟨trivial, by omega, by omega, hba, hax⟩
      | some r =>
        rw [er] at hal'; simp only [MS.alive] at hal'
        simp only [nT]; exact ⟨trivial, by omega, by omega, hba, hax⟩
  have hg := plast' 1 x y N s.r1 hy hxy hlegal hok1 hal
  by_cases hy3 : 3 ≤ y
  · -- the strip is untouched; its phases come before the destroyed rows
    refine ⟨⟨s.h, cut y s.r1, s.paths, s.extra ++ tokRows 1 x y (nT x y s.r1)⟩,
      ⟨SOK.mono (SOK_cut hok1 (by omega)) (by simp only [List.length_append]; omega), hh3⟩,
      ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
    · rcases hrel.2 t' h with hx' | hp | ⟨h1', hal'⟩ | hst
      · exact Or.inl (List.mem_append_left _ hx')
      · exact Or.inr (Or.inl hp)
      · rcases cover_plane t' h hne h1' hal' with h' | h'
        · exact Or.inr (Or.inr (Or.inl ⟨h1', h'⟩))
        · exact Or.inl (List.mem_append_right _ h')
      · exact Or.inr (Or.inr (Or.inr hst))
    · have hv := vmove_bound_pre (sph s.h) y (fun a ha => by have := (mem_chain ha).2; omega) hy
        [(1, s.r1)] [] N (1 + tok x y s.r1) (by simp) (by simp)
        (fun p hp _ => by simp at hp; subst hp; omega) (by simp; omega)
      simp only [List.map_cons, List.map_nil, List.nil_append, List.append_nil] at hv
      show SS.F _ (M + 1 + (s.extra ++ tokRows 1 x y (nT x y s.r1)).length) - (M + 1) + 1 ≤
        SS.F s (M + s.extra.length) - M
      rw [List.length_append, length_tokRows_nT, hN]
      rw [show M + 1 + (s.extra.length + tok x y s.r1) = N + (1 + tok x y s.r1) by omega]
      unfold SS.F
      simp only
      have := le_fin [(1, cut y s.r1)] (run (sph s.h) (N + (1 + tok x y s.r1)))
      have := le_run (sph s.h) (N + (1 + tok x y s.r1))
      split <;> omega
  · -- rows 1, 2 also kill the strip above the leg length `x`
    refine ⟨⟨0, cut y s.r1, s.paths, s.extra ++ tokRows 1 x y (nT x y s.r1) ++ stripToks 1 s.h x⟩,
      ⟨SOK.mono (SOK_cut hok1 (by omega)) (by simp only [List.length_append]; omega), by simp only; omega⟩,
      ⟨fun t' h => hrel.1 t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
    · rcases hrel.2 t' h with hx' | hp | ⟨h1', hal'⟩ | ⟨hk5, hkh⟩
      · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ hx'))
      · exact Or.inr (Or.inl hp)
      · rcases cover_plane t' h hne h1' hal' with h' | h'
        · exact Or.inr (Or.inr (Or.inl ⟨h1', h'⟩))
        · exact Or.inl (List.mem_append_left _ (List.mem_append_right _ h'))
      · obtain ⟨ha1', hb0', -, he'⟩ := info19_strip (hrel.1 t' h) hk5 (by omega)
        have hlt : (m19.pt t').2.1 < x := Classical.byContradiction fun hc =>
          hne (Equiv.trans3 he he' (V1_le_Rb (by omega) (by omega)))
        refine Or.inl (List.mem_append_right _ ?_)
        rcases e : m19.pt t' with ⟨k', a', b'⟩
        rw [e] at hk5 hkh ha1' hb0' hlt
        simp only at hb0' hlt ha1' hk5 hkh
        subst hb0'
        exact mem_stripToks (by omega) hkh ha1' hlt
    · show SS.F _ (M + 1 + (s.extra ++ tokRows 1 x y (nT x y s.r1) ++ stripToks 1 s.h x).length) - (M + 1) + 1 ≤
        SS.F s (M + s.extra.length) - M
      rw [List.length_append, List.length_append, length_tokRows_nT, length_stripToks, hN]
      rw [show s.h + 1 - 1 = s.h by omega]
      generalize hE : M + 1 + (s.extra.length + tok x y s.r1 + s.h * (x - 1)) = E
      generalize hZ : run (sph s.h) N = Z
      have hNZ : N ≤ Z := hZ ▸ le_run _ N
      have hsp := strip_pay (w := x - 1) hh3 (by omega : 7 ≤ N) (by omega)
      rw [hZ] at hsp
      -- pre: rows of plane 1 entered at Z, split at row y
      have hs := rows_split 1 y s.r1 Z hy (fun hn => by rw [hn]; show y - 1 ≤ (Z - 1) / 2; omega)
      have hsub := run_sublist (drows_sub 1 y s.r1 hNZ (fun hn => by omega)) Z
      have hlen : 1 ≤ (drows 1 y s.r1 N).length := by
        rw [length_drows]
        cases er : s.r1 with
        | none => show 1 ≤ (N - 1) / 2 + 1 - y; omega
        | some r => rw [er] at hal; simp only [MS.alive] at hal; show 1 ≤ r + 1 - y; omega
      have hsh := run_shift (drows 1 y s.r1 N) N (Z - N) (drows_le hy hok1)
      rw [show N + (Z - N) = Z by omega] at hsh
      have hP : 2 ≤ 2 ^ (drows 1 y s.r1 N).length := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) hlen; simpa using this
      have hm2 : 2 * (Z - N) ≤ 2 ^ (drows 1 y s.r1 N).length * (Z - N) := Nat.mul_le_mul_right _ hP
      have hpre : E ≤ run (drows 1 y s.r1 Z) Z := by omega
      have hcut : rows 1 (cut y s.r1) E = rows 1 (cut y s.r1) 0 := by cases s.r1 <;> rfl
      unfold SS.F
      simp only [sph, chain, run, fin]
      rw [hcut, show run (chain (3 + s.h) 1 s.h) N = Z from hZ, hs, run_append]
      have hmono := run_mono (rows 1 (cut y s.r1) 0) hpre
      have := le_run (rows 1 (cut y s.r1) 0) E
      split <;> omega

theorem step19 (A : Tree → Prop) (s : SS) (M : Nat) (hM : 7 ≤ M) (hok : s.Ok (M + s.extra.length))
    (hrel : Rel19 A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) :
    ∃ s' : SS, s'.Ok (M + 1 + s'.extra.length) ∧ Rel19 (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  rcases hrel.2 t ht with hx | ⟨hp, h0⟩ | ⟨h1, hal⟩ | ⟨hk5, hkh⟩
  · exact step19_tok A s M hok hrel t ht hx
  · exact step19_path A s M hM hok hrel t ht hsz hp h0
  · exact step19_plane A s M hM hok hrel t ht hsz h1 hal
  · exact step19_strip A s M hM hok hrel t ht hsz hk5 hkh

def init19 : SS := ⟨3, none, true, tokIdx19.map fun k => (k, 0, 0)⟩

theorem init19_val : init19.phi 7 ≤ restBound := by native_decide

theorem bound19 (seq : List Tree) (h : Continues o19 seq) : seq.length - 3 ≤ restBound := by
  refine Nat.le_trans ?_ init19_val
  suffices key : ∀ n k (s : SS), seq.length - k = n → 3 ≤ k → s.Ok (k + 4 + s.extra.length) →
      Rel19 (AliveAt o19 seq k) s → seq.length - k ≤ s.phi (k + 4) by
    refine key _ 3 _ rfl (Nat.le_refl _) ⟨trivial, by decide⟩ ⟨fun t ht => ht.1, fun t ht => ?_⟩
    rcases info19 ht.1 with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨hk, ha, hb⟩ | ⟨hk5, hk7, -⟩
    · exact Or.inr (Or.inl ⟨rfl, h0⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, trivial⟩))
    · refine Or.inl ?_
      show m19.pt t ∈ tokIdx19.map fun k => (k, 0, 0)
      rcases e : m19.pt t with ⟨k, a, b⟩
      rw [e] at hk ha hb
      simp only at ha hb
      subst ha hb
      exact List.mem_map.mpr ⟨k, hk, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hk5, by show (m19.pt t).1 ≤ 4 + 3; omega⟩))
  intro n
  induction n with
  | zero => intro k s hn _ _ _; omega
  | succ n ih =>
    intro k s hn hk hok hrel
    have hks : k < seq.length := by omega
    have hA : AliveAt o19 seq k seq[k] :=
      ⟨fun x hx => h.2.2 x hx k hks hk, fun j hj h3 hjk => h.2.1 j k hjk hks h3⟩
    have hsz : seq[k].size ≤ k + 4 := h.1 k hks hk
    obtain ⟨s', hok', hrel', hphi⟩ := step19 (AliveAt o19 seq k) s (k + 4) (by omega) hok hrel seq[k] hA hsz
    have hrel'' : Rel19 (AliveAt o19 seq (k + 1)) s' :=
      ⟨fun t ht => ht.1, fun t ht => hrel'.2 t ⟨⟨ht.1, fun j hj h3 hjk => ht.2 j hj h3 (by omega)⟩,
        ht.2 k hks hk (by omega)⟩⟩
    have e : k + 4 + 1 = k + 1 + 4 := by omega
    rw [e] at hphi hok'
    have := ih (k + 1) s' (by omega) (by omega) hok' hrel''
    omega
