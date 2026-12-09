import TreeCert.Op20Check
import TreeCert.Op20Sound

/-! # Opening #20: the bound -/

open Tree Phase MP

theorem checks20_facts :
    levels20.length = 60 ∧ levels20.head? = some [Prof.full] ∧ levels20.getLast? = some [] ∧
    (∀ j, j < 59 → stepOK (levels20.getD j []) (levels20.getD (j + 1) []) (j + 7) = true) ∧
    (∀ L ∈ levels20, ∀ P ∈ L, P.wf = true) ∧
    (∀ j, j < 60 → worstAt j (levels20.getD j []) ≤ restBound) := by
  have h := checks20_ok
  simp only [checks20, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem stepOK_sound {L L' : List Prof} {lim : Nat} (h : stepOK L L' lim = true) {P : Prof} (hP : P ∈ L)
    {e : Pt} (he : e ∈ P.legal lim) : ∃ Q ∈ L', (P.play e).le Q = true := by
  unfold stepOK at h
  simp only [List.all_eq_true] at h
  have := h P hP e he
  split at this
  · rename_i i _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    refine ⟨L'.getD i Prof.full, ?_, this.2⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this.1]
    exact List.getElem_mem _
  · simp at this

theorem levels_wf {j : Nat} {P : Prof} (hP : P ∈ levels20.getD j []) : P.WF := by
  apply Prof.wf_WF
  have h := checks20_facts.2.2.2.2.1
  rw [List.getD_eq_getElem?_getD] at hP
  by_cases hj : j < levels20.length
  · rw [List.getElem?_eq_getElem hj] at hP
    exact h _ (List.getElem_mem hj) P hP
  · rw [List.getElem?_eq_none (by omega)] at hP; simp at hP

def isA (t : Tree) : Prop := (k20.pt t).1 = 2 ∨ (k20.pt t).1 = 3 ∨ (k20.pt t).1 = 4

theorem stageA (seq : List Tree) (h : Continues o20 seq) : ∀ j, j < 60 → 3 + j ≤ seq.length →
    (∀ i (hi : i < seq.length), 3 ≤ i → i < 3 + j → isA seq[i]) →
    ∃ P ∈ levels20.getD j [], ∀ t, AliveAt o20 seq (3 + j) t → P.Sem t := by
  intro j
  induction j with
  | zero =>
    intro _ _ _
    refine ⟨Prof.full, ?_, fun t _ => Prof.full_sem t⟩
    have := checks20_facts.2.1
    rw [List.getD_eq_getElem?_getD]
    cases e : levels20 with
    | nil => rw [e] at this; simp at this
    | cons L rest => rw [e] at this; simp at this; simp [this]
  | succ j ih =>
    intro hj hlen hA
    obtain ⟨P, hP, hsem⟩ := ih (by omega) (by omega) (fun i hi h3 hij => hA i hi h3 (by omega))
    have hks : 3 + j < seq.length := by omega
    have hA0 := hA (3 + j) hks (by omega) (by omega)
    have halive : AliveAt o20 seq (3 + j) seq[3 + j] :=
      ⟨fun x hx => h.2.2 x hx (3 + j) hks (by omega), fun i hi h3 hij => h.2.1 i (3 + j) hij hks h3⟩
    have hsz : seq[3 + j].size ≤ j + 7 := by have := h.1 (3 + j) hks (by omega); omega
    have hleg := Prof.legal_complete halive.1 hA0 (hsem _ halive) hsz (by unfold YY; omega)
    obtain ⟨Q, hQ, hle⟩ := stepOK_sound (checks20_facts.2.2.2.1 j (by omega)) hP hleg
    refine ⟨Q, hQ, fun t ht => ?_⟩
    have ht' : AliveAt o20 seq (3 + j) t := ⟨ht.1, fun i hi h3 hij => ht.2 i hi h3 (by omega)⟩
    have hne : ¬ Emb seq[3 + j] t := ht.2 (3 + j) hks (by omega) (by omega)
    have hw := levels_wf hP
    exact Prof.le_sem hle (levels_wf hQ)
      (Prof.play_sound hw halive.1 ht.1 hA0 (by unfold YY; omega) (hsem t ht') hne)

namespace Prof

theorem bv_le {P : Prof} (hw : P.WF) (y : Nat) : P.bv y ≤ INF := hw.iB _
theorem dv_le {P : Prof} (hw : P.WF) (r : Nat) : P.dv r ≤ INF := hw.iD _

theorem bv_anti {P : Prof} (hw : P.WF) {y y' : Nat} (h1 : 1 ≤ y) (h : y ≤ y') : P.bv y' ≤ P.bv y :=
  hw.mB _ _ (by unfold YY; omega) (by unfold YY; omega)

theorem dv_anti {P : Prof} (hw : P.WF) {r r' : Nat} (h1 : 1 ≤ r) (h : r ≤ r') : P.dv r' ≤ P.dv r :=
  hw.mD _ _ (by unfold YY; omega) (by unfold YY; omega)

/-- Below `entA`, the rows are full. -/
theorem lt_entA {P : Prof} (hw : P.WF) {y y' : Nat} (hy' : 1 ≤ y') (hyy : y' < y) (hinf : P.bv y' = INF) :
    y' ≤ P.entA y := by
  unfold entA
  have : y' ≤ (List.range y).findIdx (fun i => decide (P.bv (i + 1) < INF)) := by
    apply List.le_findIdx_of_not (by simp; omega)
    intro i hi
    simp only [List.getElem_range, decide_eq_true_eq, Nat.not_lt]
    have := bv_anti hw (y := i + 1) (y' := y') (by omega) (by omega)
    have := bv_le hw (i + 1)
    simp only [decide_eq_false_iff_not, Nat.not_lt]
    omega
  exact Nat.le_min.mpr ⟨this, by omega⟩

theorem lt_entF {P : Prof} (hw : P.WF) {y r : Nat} (hr : 1 ≤ r) (hry : r + 2 ≤ y) (hinf : P.dv r = INF) :
    r ≤ P.entF y := by
  unfold entF
  have : r ≤ (List.range y).findIdx (fun i => decide (P.dv (i + 1) < INF)) := by
    apply List.le_findIdx_of_not (by simp; omega)
    intro i hi
    simp only [List.getElem_range, decide_eq_true_eq, Nat.not_lt]
    have := dv_anti hw (r := i + 1) (r' := r) (by omega) (by omega)
    have := dv_le hw (i + 1)
    simp only [decide_eq_false_iff_not, Nat.not_lt]
    omega
  exact Nat.le_min.mpr ⟨this, by omega⟩

theorem foldl_min_ge {c : Nat} : ∀ (l : List Nat) (init : Nat), c ≤ init → (∀ x ∈ l, c ≤ x) → c ≤ l.foldl min init
  | [], _, h, _ => h
  | x :: l, init, h, hl => by
    simp only [List.foldl_cons]
    exact foldl_min_ge l _ (Nat.le_min.mpr ⟨h, hl x (by simp)⟩) (fun y hy => hl y (by simp [hy]))

/-- The last row is the least. -/
theorem last_le_min {P : Prof} (hw : P.WF) : P.bv YY ≤ P.B.foldl min INF := by
  apply foldl_min_ge _ _ (bv_le hw _)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h1 := hw.mB i (YY - 1) (by rw [hw.lB] at hi; unfold YY at hi ⊢; omega) (by unfold YY; omega)
  unfold bv
  rw [show min YY YY - 1 = YY - 1 by unfold YY; rfl]
  have e : P.B.getD i INF = P.B[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [e] at h1
  exact h1

end Prof

theorem entry_rel (P : Prof) (hw : P.WF) (j x y : Nat) (t1 : Tree) (he1 : Equiv t1 (V3 1 x y)) (hy : 1 ≤ y)
    (hxy : y ≤ x) (hlegal : 1 + x + y ≤ j + 7) (hj : j < 60) (A : Tree → Prop)
    (hA : ∀ t, A t → Alive o20 t ∧ P.Sem t ∧ ¬ Emb t1 t) : RelB A (P.entry (j + 6 - y) y) := by
  have hI := Prof.INF_big
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = j + 6 - y := ⟨_, rfl⟩
  rw [← hx0]
  have hxx : x ≤ x0 := by omega
  have hYY : x0 < YY := by unfold YY; omega
  refine ⟨fun t h => (hA t h).1, fun t h => ?_⟩
  obtain ⟨ht, hs, hne⟩ := hA t h
  have mem : ∀ q : Pt, q ∈ tokRows 1 x0 y (x0 - y) ∨ q ∈ P.tokF3 x0 y ∨ q ∈ P.tokF4 x0 y ∨ q ∈ P.tokRay x0 y →
      q ∈ (P.entry x0 y).extra := by
    intro q hq
    simp only [Prof.entry, List.mem_append]
    rcases hq with hq | hq | hq | hq <;> simp [hq]
  rcases info20 ht with ⟨h0, -⟩ | ⟨h1, hb1, hba, -, he⟩ | ⟨h2, hx1, hb0, -, he⟩ |
      ⟨h3, hp1, hy1, -, he⟩ | ⟨h4, -⟩
  · exact Or.inr (Or.inl ⟨rfl, h0⟩)
  · by_cases hc : (k20.pt t).2.2 ≤ y - 1
    · exact Or.inr (Or.inr (Or.inl ⟨h1, hc⟩))
    · have hlt : (k20.pt t).2.1 < x := Classical.byContradiction fun hc' =>
        hne (Equiv.trans3 he1 he (V1_le_V1 (by omega) (by omega)))
      refine Or.inl (mem _ (Or.inl ?_))
      rw [key20_ne4 (by omega)]
      rcases e : k20.pt t with ⟨i, a', b'⟩
      rw [e] at h1 hb1 hba hc hlt
      simp only at h1 hb1 hba hc hlt
      subst h1
      exact mem_tokRows.mpr ⟨rfl, by omega, by omega, hba, by omega⟩
  · by_cases hR : P.entR y = true
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, hR⟩)))
    · refine Or.inl (mem _ (Or.inr (Or.inr (Or.inr ?_))))
      rw [key20_ne4 (by omega)]
      have hsE := hs.2.2 h2
      unfold Prof.semE at hsE
      have hEx := hw.iE
      simp only [Prof.tokRay, hR, Bool.false_eq_true, ite_false]
      simp only [Prof.entR, Bool.and_eq_true, decide_eq_true_eq, not_and] at hR
      have hlt : (k20.pt t).2.1 < min P.Ex (if y = 1 then x0 else INF) := by
        rw [Nat.lt_min]
        by_cases hy1 : y = 1
        · have : (k20.pt t).2.1 < x := Classical.byContradiction fun hc' =>
            hne (Equiv.trans3 he1 he (V1_le_R (by omega) (by omega)))
          simp only [hy1, ite_true]
          refine ⟨?_, by omega⟩
          rcases hsE with h' | h'
          · rw [h']; omega
          · exact h'
        · simp only [hy1, ite_false]
          have : P.Ex < INF := by
            by_cases hE : INF ≤ P.Ex
            · exact absurd (hR hE) (by omega)
            · omega
          refine ⟨by rcases hsE with h' | h' <;> omega, by omega⟩
      rcases e : k20.pt t with ⟨i, a', b'⟩
      rw [e] at h2 hx1 hb0 hlt
      exact mem_cutRay.mpr ⟨h2, hx1, hlt, hb0⟩
  · have hsB := hs.1 h3
    unfold Prof.semB at hsB
    by_cases hc : (k20.pt t).2.2 ≤ P.entA y ∨ (k20.pt t).2.1 ≤ P.entB y
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hc⟩))))
    · refine Or.inl (mem _ (Or.inr (Or.inl ?_)))
      rw [key20_ne4 (by omega)]
      rcases e : k20.pt t with ⟨i, p, y'⟩
      rw [e] at h3 hp1 hy1 he hc hsB
      simp only at h3 hp1 hy1 he hc hsB
      subst h3
      have k1 : y ≤ y' → p + 2 ≤ x := fun hc' => Classical.byContradiction fun hc'' =>
        hne (Equiv.trans3 he1 he (V1_le_F3 hp1 (Or.inl ⟨by omega, hc'⟩)))
      have k2 : x ≤ y' → p + 2 ≤ y := fun hc' => Classical.byContradiction fun hc'' =>
        hne (Equiv.trans3 he1 he (V1_le_F3 hp1 (Or.inr ⟨by omega, hc'⟩)))
      -- rows beyond the table hold no tokens
      have hyY : y' ≤ YY := Classical.byContradiction fun hgt => by
        have hp2 := k2 (by omega)
        have hl := Prof.last_le_min hw
        have hbv : P.bv y' = P.bv YY := by unfold Prof.bv; congr 1; unfold YY at *; omega
        have : p ≤ P.entB y := by
          unfold Prof.entB
          rcases hsB with h' | h'
          · have : P.bv YY = INF := by rw [← hbv]; exact h'
            have := Prof.bv_le hw YY
            have := Prof.foldl_min_ge (c := INF) P.B INF (Nat.le_refl _) (fun z hz => by
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
              have h1 := hw.mB k (YY - 1) (by rw [hw.lB] at hk; unfold YY at hk ⊢; omega) (by unfold YY; omega)
              have e2 : P.B.getD k INF = P.B[k] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
              have e3 : P.B.getD (YY - 1) INF = P.bv YY := by unfold Prof.bv; rfl
              omega)
            omega
          · omega
        omega
      have hT : p < P.capT x0 y y' := by
        unfold Prof.capT
        rw [Nat.lt_min, Nat.lt_min]
        refine ⟨?_, ?_, ?_⟩
        · rcases hsB with h' | h'
          · by_cases hyy : y ≤ y'
            · rw [h']; have := k1 hyy; omega
            · exact absurd (Prof.lt_entA hw (y := y) hy1 (by omega) h') (by omega)
          · exact h'
        · split
          · have := k1 (by omega); omega
          · by_cases hyy : y ≤ y'
            · have := k1 hyy; omega
            · rcases hsB with h' | h'
              · exact absurd (Prof.lt_entA hw (y := y) hy1 (by omega) h') (by omega)
              · have := Prof.bv_le hw y'; omega
        · split
          · have := k2 (by omega); omega
          · by_cases hyy : y ≤ y'
            · have := k1 hyy; omega
            · rcases hsB with h' | h'
              · exact absurd (Prof.lt_entA hw (y := y) hy1 (by omega) h') (by omega)
              · have := Prof.bv_le hw y'; omega
      unfold Prof.tokF3
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
      refine ⟨y' - P.entA y - 1, by omega, p - P.entB y - 1, ?_, trivial, by omega, by omega⟩
      rw [show P.entA y + 1 + (y' - P.entA y - 1) = y' by omega]; omega
  · obtain ⟨hr1, hrp, -, he⟩ := infoF4 ht h4
    have hsD := hs.2.1 h4
    unfold Prof.semD at hsD
    by_cases hc : (key20 (k20.pt t)).2.2 ≤ P.entF y
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, hc⟩))))
    · refine Or.inl (mem _ (Or.inr (Or.inr (Or.inl ?_))))
      have hk1 := key20_fst (k20.pt t)
      rcases e : key20 (k20.pt t) with ⟨i, hi, lo⟩
      rw [e] at hr1 hrp he hc hsD hk1
      simp only at hr1 hrp he hc hsD hk1
      rw [h4] at hk1; subst hk1
      have k1 : y ≤ lo + 1 → hi + 2 ≤ x := fun hc' => Classical.byContradiction fun hc'' =>
        hne (Equiv.trans3 he1 he (V1_le_F4 (by omega) hr1 (by omega) hc'))
      have hloY : lo ≤ YY := Classical.byContradiction fun hgt => by
        have := k1 (by unfold YY at *; omega); unfold YY at *; omega
      have hT : hi < P.capD x0 y lo := by
        unfold Prof.capD
        rw [Nat.lt_min]
        refine ⟨?_, ?_⟩
        · rcases hsD with h' | h'
          · by_cases hyy : y ≤ lo + 1
            · rw [h']; have := k1 hyy; omega
            · exact absurd (Prof.lt_entF hw (y := y) hr1 (by omega) h') (by omega)
          · exact h'
        · split
          · have := k1 (by omega); omega
          · rcases hsD with h' | h'
            · exact absurd (Prof.lt_entF hw (y := y) hr1 (by omega) h') (by omega)
            · have := Prof.dv_le hw lo; omega
      unfold Prof.tokF4
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
      refine ⟨lo - P.entF y - 1, by omega, hi - lo, ?_, trivial, by omega, by omega⟩
      rw [show P.entF y + 1 + (lo - P.entF y - 1) = lo by omega]; omega

theorem entry_ok (P : Prof) (x0 y N : Nat) (hy : 1 ≤ y) (hN : 2 * y + 2 ≤ N) : (P.entry x0 y).Ok N := by
  refine ⟨by simp only [Prof.entry]; omega, by simp only [Prof.entry, Prof.entA]; omega, ?_, ?_, ?_⟩
  · simp only [Prof.entry, Prof.entB]; omega
  · simp only [Prof.entry, Prof.entF]; omega
  · simp only [Prof.entry, Prof.entR]
    by_cases h : 2 ≤ y
    · right; omega
    · left; simp [h]

theorem phi_le_phiUp (s : SB) (M : Nat) : s.phi M ≤ s.phiUp M := by
  unfold SB.phi SB.phiUp SB.FB
  have := run_mono (rows 1 (some s.r1) 0) (sched4_le_sort _ s.chA s.chB s.chF s.chR rfl (M + s.extra.length))
  split <;> omega

theorem le_worstAt {j : Nat} {L : List Prof} {P : Prof} (hP : P ∈ L) {y : Nat} (hy : 1 ≤ y)
    (hyx : y ≤ j + 6 - y) : j + 1 + (P.entry (j + 6 - y) y).phiUp (j + 8) ≤ worstAt j L := by
  unfold worstAt
  apply le_maxList
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range, Option.ite_none_right_eq_some, Option.some.injEq]
  exact ⟨P, hP, y, by omega, ⟨hy, hyx⟩, rfl⟩

def toksP (q : Nat) : List Pt :=
  cutRay 0 q ++ tokRows 1 (q - 1) 1 (q - 2) ++ cutRay 2 (q - 2) ++ rectK 3 1 (q - 3) 1 (q - 2) ++
    tokRows 4 (q - 2) 1 (q - 3)

theorem path_rel (q : Nat) (t1 : Tree) (he1 : Equiv t1 (pth (q - 1))) (A : Tree → Prop)
    (hA : ∀ t, A t → Alive o20 t ∧ ¬ Emb t1 t) : RelB A ⟨0, 0, 0, false, 0, false, toksP q⟩ := by
  refine ⟨fun t h => (hA t h).1, fun t h => Or.inl ?_⟩
  obtain ⟨ht, hne⟩ := hA t h
  show key20 (k20.pt t) ∈ toksP q
  unfold toksP
  simp only [List.mem_append]
  rcases info20 ht with ⟨h0, hv1, he, -, hb0⟩ | ⟨h1, hb1, hba, -, he⟩ | ⟨h2, hx1, hb0, -, he⟩ |
      ⟨h3, hp1, hy1, -, he⟩ | ⟨h4, -⟩
  · have hlt : (k20.pt t).2.1 < q := Classical.byContradiction fun hc =>
      hne (Emb.trans he1.1 (Emb.trans (emb_pth (by omega)) he.2.1))
    rw [key20_ne4 (by omega)]
    rcases e : k20.pt t with ⟨i, a', b'⟩
    rw [e] at h0 hv1 hlt hb0
    exact Or.inl (Or.inl (Or.inl (Or.inl (mem_cutRay.mpr ⟨h0, hv1, hlt, hb0⟩))))
  · have hlt : (k20.pt t).2.1 + 2 ≤ q := Classical.byContradiction fun hc =>
      hne (Emb.trans he1.1 (Emb.trans (P_le_V1 (by omega) (by omega)) he.2.1))
    rw [key20_ne4 (by omega)]
    rcases e : k20.pt t with ⟨i, a', b'⟩
    rw [e] at h1 hb1 hba hlt
    simp only at h1 hb1 hba hlt
    subst h1
    exact Or.inl (Or.inl (Or.inl (Or.inr (mem_tokRows.mpr ⟨rfl, by omega, by omega, hba, by omega⟩))))
  · have hlt : (k20.pt t).2.1 + 3 ≤ q := Classical.byContradiction fun hc =>
      hne (Emb.trans he1.1 (Emb.trans (P_le_R hx1 (by omega)) he.2.1))
    rw [key20_ne4 (by omega)]
    rcases e : k20.pt t with ⟨i, a', b'⟩
    rw [e] at h2 hx1 hb0 hlt
    simp only at h2 hx1 hb0 hlt
    exact Or.inl (Or.inl (Or.inr (mem_cutRay.mpr ⟨h2, hx1, by omega, hb0⟩)))
  · rw [key20_ne4 (by omega)]
    rcases e : k20.pt t with ⟨i, p, y'⟩
    rw [e] at h3 hp1 hy1 he
    simp only at h3 hp1 hy1 he
    subst h3
    have h1 : p + 3 ≤ q := Classical.byContradiction fun hc =>
      hne (Emb.trans he1.1 (Emb.trans (P_le_F3 hp1 hy1 (Or.inl (by omega))) he.2.1))
    have h2 : y' + 2 ≤ q := Classical.byContradiction fun hc =>
      hne (Emb.trans he1.1 (Emb.trans (P_le_F3 hp1 hy1 (Or.inr (by omega))) he.2.1))
    exact Or.inl (Or.inr (mem_rectK (by omega) (by omega) (by omega) (by omega)))
  · obtain ⟨hr1, hrp, -, he⟩ := infoF4 ht h4
    have hlt : (key20 (k20.pt t)).2.1 + 3 ≤ q := Classical.byContradiction fun hc =>
      hne (Emb.trans he1.1 (Emb.trans (P_le_F4 (by omega) (by omega)) he.2.1))
    have hk1 := key20_fst (k20.pt t)
    rcases e : key20 (k20.pt t) with ⟨i, a', b'⟩
    rw [e] at hlt hr1 hrp hk1
    simp only at hlt hr1 hrp hk1
    rw [h4] at hk1; subst hk1
    exact Or.inr (mem_tokRows.mpr ⟨rfl, by omega, by omega, hrp, by omega⟩)

theorem toksP_small (q : Nat) (hq : q ≤ 70) : (toksP q).length ≤ 20000 := by
  simp only [toksP, List.length_append, length_cutRay, length_tokRows, length_rectK]
  have h1 := Phase.tsum_le_mul (q - 1 - 1) (q - 2)
  have h2 := Phase.tsum_le_mul (q - 2 - 1) (q - 3)
  have h3 : (q - 2) * (q - 1 - 1) ≤ 70 * 70 := Nat.mul_le_mul (by omega) (by omega)
  have h4 : (q - 3) * (q - 2 - 1) ≤ 70 * 70 := Nat.mul_le_mul (by omega) (by omega)
  have h5 : (q - 3) * (q - 2) ≤ 70 * 70 := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem restBound_big : 30000 ≤ restBound := by unfold restBound; decide

theorem phiUp_empty (ex : List Pt) (M : Nat) : SB.phiUp ⟨0, 0, 0, false, 0, false, ex⟩ M = ex.length := by
  simp [SB.phiUp, SB.chA, SB.chB, SB.chF, SB.chR, chain, rows, MP.ht, sortRun, sort, run]

theorem levels59 : levels20.getD 59 [] = [] := by
  obtain ⟨h1, -, h3, -⟩ := checks20_facts
  rw [List.getLast?_eq_getElem?, h1] at h3
  rw [List.getD_eq_getElem?_getD, show (59 : Nat) = 60 - 1 from rfl, h3]
  rfl

theorem bound20 (seq : List Tree) (h : Continues o20 seq) : seq.length - 3 ≤ restBound := by
  have hrb := restBound_big
  suffices key : ∀ n j, 59 - j = n → j < 60 → 3 + j ≤ seq.length →
      (∀ i (hi : i < seq.length), 3 ≤ i → i < 3 + j → isA seq[i]) → seq.length - 3 ≤ restBound by
    by_cases hs : 3 ≤ seq.length
    · exact key _ 0 rfl (by decide) (by omega) (fun i _ h3 hi => absurd hi (by omega))
    · omega
  intro n
  induction n with
  | zero =>
    intro j hn hj hlen hA
    obtain ⟨P, hP, -⟩ := stageA seq h j hj hlen hA
    rw [show j = 59 by omega, levels59] at hP
    simp at hP
  | succ n ih =>
    intro j hn hj hlen hA
    obtain ⟨P, hP, hsem⟩ := stageA seq h j hj hlen hA
    by_cases hend : seq.length = 3 + j
    · omega
    have hks : 3 + j < seq.length := by omega
    have halive : AliveAt o20 seq (3 + j) seq[3 + j] :=
      ⟨fun x hx => h.2.2 x hx (3 + j) hks (by omega), fun i hi h3 hij => h.2.1 i (3 + j) hij hks h3⟩
    have hsz : seq[3 + j].size ≤ j + 7 := by have := h.1 (3 + j) hks (by omega); omega
    by_cases hAt : isA seq[3 + j]
    · exact ih (j + 1) (by omega) (by omega) (by omega) (fun i hi h3 hij => by
        rcases (by omega : i < 3 + j ∨ i = 3 + j) with h' | h'
        · exact hA i hi h3 h'
        · subst h'; exact hAt)
    have hA4 : ∀ t, AliveAt o20 seq (4 + j) t → AliveAt o20 seq (3 + j) t ∧ ¬ Emb seq[3 + j] t := fun t ht =>
      ⟨⟨ht.1, fun i hi h3 hij => ht.2 i hi h3 (by omega)⟩, ht.2 (3 + j) hks (by omega) (by omega)⟩
    rcases info20 halive.1 with ⟨h0, hq1, he, hqs, -⟩ | ⟨h1, hy, hxy, hts, he⟩ | ⟨h2, -⟩ | ⟨h3, -⟩ | ⟨h4, -⟩
    · -- a path ends stage A
      generalize hq : (k20.pt seq[3 + j]).2.1 = q at hq1 he hqs
      have hrel := path_rel q seq[3 + j] he (AliveAt o20 seq (4 + j)) fun t ht => ⟨ht.1, (hA4 t ht).2⟩
      have hb := boundB seq h _ (4 + j) ⟨0, 0, 0, false, 0, false, toksP q⟩ rfl (by omega)
        ⟨by simp only; omega, Nat.le_refl _, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩ hrel
      have := phi_le_phiUp ⟨0, 0, 0, false, 0, false, toksP q⟩ (4 + j + 4)
      rw [phiUp_empty] at this
      have := toksP_small q (by omega)
      omega
    · -- plane 1's first move
      generalize hx : (k20.pt seq[3 + j]).2.1 = x at hxy hts he
      generalize hyy : (k20.pt seq[3 + j]).2.2 = y at hy hxy hts he
      have hw := levels_wf hP
      have hrel := entry_rel P hw j x y seq[3 + j] he hy hxy (by omega) hj (AliveAt o20 seq (4 + j)) fun t ht =>
        ⟨ht.1, hsem t (hA4 t ht).1, (hA4 t ht).2⟩
      have hok := entry_ok P (j + 6 - y) y (4 + j + 4 + (P.entry (j + 6 - y) y).extra.length) hy (by omega)
      have hb := boundB seq h _ (4 + j) _ rfl (by omega) hok hrel
      have h1' := phi_le_phiUp (P.entry (j + 6 - y) y) (4 + j + 4)
      have h2' := le_worstAt hP hy (j := j) (by omega)
      have h3' := checks20_facts.2.2.2.2.2 j hj
      rw [show 4 + j + 4 = j + 8 by omega] at h1' hb
      omega
    all_goals exact absurd (by unfold isA; omega) hAt
