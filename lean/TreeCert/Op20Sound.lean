import TreeCert.Op20A

/-! # Opening #20: soundness of the stage-A profiles -/

open Tree Phase MP

namespace Prof

def semB (P : Prof) (p y : Nat) : Prop := P.bv y = INF ∨ p < P.bv y
def semD (P : Prof) (hi lo : Nat) : Prop := P.dv lo = INF ∨ hi < P.dv lo
def semE (P : Prof) (x : Nat) : Prop := P.Ex = INF ∨ x < P.Ex

theorem getD_mapIdx_lt {l : List Nat} {f : Nat → Nat → Nat} {i d : Nat} (h : i < l.length) :
    (l.mapIdx f).getD i d = f i (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem h, Option.map_some,
    Option.getD_some]

theorem getD_map_lt {l : List Nat} {f : Nat → Nat} {i d : Nat} (h : i < l.length) :
    (l.map f).getD i d = f (l.getD i d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem getD_indep {l : List Nat} {i d d' : Nat} (h : i < l.length) : l.getD i d = l.getD i d' := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem play3_eq (P : Prof) (p0 y0 : Nat) : P.play (3, p0, y0) =
    ⟨P.B.mapIdx fun i v => if y0 ≤ i + 1 then min v p0 else v,
     P.D.mapIdx fun i v =>
       let v1 := if y0 ≤ i + 2 then min v p0 else v
       if p0 ≤ i + 1 then min v1 (y0 - 1) else v1,
     P.Ex⟩ := rfl

theorem play4_eq (P : Prof) (p0 r0 : Nat) : P.play (4, p0, r0) =
    ⟨P.B, P.D.mapIdx fun i v => if r0 ≤ i + 1 then min v p0 else v, P.Ex⟩ := rfl

theorem play2_eq (P : Prof) (x0 z : Nat) : P.play (2, x0, z) =
    ⟨P.B.map fun v => min v x0, P.D.map fun v => min v x0, min P.Ex x0⟩ := rfl

structure WF (P : Prof) : Prop where
  lB : P.B.length = YY
  lD : P.D.length = YY
  iB : ∀ i, P.B.getD i INF ≤ INF
  iD : ∀ i, P.D.getD i INF ≤ INF
  iE : P.Ex ≤ INF
  mB : ∀ i j, i ≤ j → j < YY → P.B.getD j INF ≤ P.B.getD i INF
  mD : ∀ i j, i ≤ j → j < YY → P.D.getD j INF ≤ P.D.getD i INF

theorem getD_le_of_all {l : List Nat} {c : Nat} (h : l.all (· ≤ c) = true) (_hc : 0 < c) (i : Nat) :
    l.getD i c ≤ c := by
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < l.length
  · rw [List.getElem?_eq_getElem hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega)]; simp

theorem wf_WF {P : Prof} (h : P.wf = true) : P.WF := by
  simp only [wf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hB, hD⟩, hiB⟩, hiD⟩, hE⟩, hm⟩ := h
  have step : ∀ i, i + 1 < YY → P.B.getD (i + 1) INF ≤ P.B.getD i INF ∧ P.D.getD (i + 1) INF ≤ P.D.getD i INF := by
    intro i hi
    have := hm i (by unfold YY at hi ⊢; omega)
    rw [getD_indep (l := P.B) (i := i + 1) (d' := INF) (by omega), getD_indep (l := P.B) (i := i) (d' := INF) (by omega),
      getD_indep (l := P.D) (i := i + 1) (d' := INF) (by omega), getD_indep (l := P.D) (i := i) (d' := INF) (by omega)] at this
    exact this
  refine ⟨hB, hD, fun i => getD_le_of_all (by simpa using hiB) (by decide) i,
    fun i => getD_le_of_all (by simpa using hiD) (by decide) i, hE, ?_, ?_⟩
  · intro i j hij hj
    induction j with
    | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
    | succ j ih =>
      rcases (by omega : i = j + 1 ∨ i ≤ j) with rfl | h'
      · exact Nat.le_refl _
      · exact Nat.le_trans (step j hj).1 (ih h' (by omega))
  · intro i j hij hj
    induction j with
    | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
    | succ j ih =>
      rcases (by omega : i = j + 1 ∨ i ≤ j) with rfl | h'
      · exact Nat.le_refl _
      · exact Nat.le_trans (step j hj).2 (ih h' (by omega))

theorem bv_play3 {P : Prof} (hw : P.WF) {p0 y0 y : Nat} (hy : 1 ≤ y) :
    (P.play (3, p0, y0)).bv y = if y0 ≤ min y YY then min (P.bv y) p0 else P.bv y := by
  rw [play3_eq]; unfold bv
  rw [getD_mapIdx_lt (by rw [hw.lB]; unfold YY; omega)]
  simp only [show min y YY - 1 + 1 = min y YY by unfold YY; omega]

theorem dv_play3 {P : Prof} (hw : P.WF) {p0 y0 r : Nat} (hr : 1 ≤ r) :
    (P.play (3, p0, y0)).dv r =
      (if p0 ≤ min r YY then min (if y0 ≤ min r YY + 1 then min (P.dv r) p0 else P.dv r) (y0 - 1)
        else (if y0 ≤ min r YY + 1 then min (P.dv r) p0 else P.dv r)) := by
  rw [play3_eq]; unfold dv
  rw [getD_mapIdx_lt (by rw [hw.lD]; unfold YY; omega)]
  simp only [show min r YY - 1 + 1 = min r YY by unfold YY; omega, show min r YY - 1 + 2 = min r YY + 1 by unfold YY; omega]

theorem bv_play4 (P : Prof) (p0 r0 y : Nat) : (P.play (4, p0, r0)).bv y = P.bv y := rfl

theorem dv_play4 {P : Prof} (hw : P.WF) {p0 r0 r : Nat} (hr : 1 ≤ r) :
    (P.play (4, p0, r0)).dv r = if r0 ≤ min r YY then min (P.dv r) p0 else P.dv r := by
  rw [play4_eq]; unfold dv
  rw [getD_mapIdx_lt (by rw [hw.lD]; unfold YY; omega)]
  simp only [show min r YY - 1 + 1 = min r YY by unfold YY; omega]

theorem bv_play2 {P : Prof} (hw : P.WF) {x0 z y : Nat} (hy : 1 ≤ y) : (P.play (2, x0, z)).bv y = min (P.bv y) x0 := by
  rw [play2_eq]; unfold bv
  rw [getD_map_lt (by rw [hw.lB]; unfold YY; omega)]

theorem dv_play2 {P : Prof} (hw : P.WF) {x0 z r : Nat} (hr : 1 ≤ r) : (P.play (2, x0, z)).dv r = min (P.dv r) x0 := by
  rw [play2_eq]; unfold dv
  rw [getD_map_lt (by rw [hw.lD]; unfold YY; omega)]

theorem ex_play2 (P : Prof) (x0 z : Nat) : (P.play (2, x0, z)).Ex = min P.Ex x0 := rfl
theorem ex_play3 (P : Prof) (p0 y0 : Nat) : (P.play (3, p0, y0)).Ex = P.Ex := rfl
theorem ex_play4 (P : Prof) (p0 r0 : Nat) : (P.play (4, p0, r0)).Ex = P.Ex := rfl

end Prof

namespace Prof

theorem semMin {v p c : Nat} (h : v = INF ∨ p < v) (hp : p < c) (hc : c < INF) : min v c = INF ∨ p < min v c := by
  right; rcases h with h | h
  · rw [h, Nat.min_def]; split <;> omega
  · rw [Nat.min_def]; split <;> omega

/-- What a profile says about an alive tree. -/
def Sem (P : Prof) (t : Tree) : Prop :=
  ((k20.pt t).1 = 3 → P.semB (k20.pt t).2.1 (k20.pt t).2.2) ∧
  ((k20.pt t).1 = 4 → P.semD (key20 (k20.pt t)).2.1 (key20 (k20.pt t)).2.2) ∧
  ((k20.pt t).1 = 2 → P.semE (k20.pt t).2.1)

theorem INF_big : (100 : Nat) < INF := by decide

theorem play_sound {P : Prof} (hw : P.WF) {t0 t : Tree} (ht0 : Alive o20 t0) (ht : Alive o20 t)
    (hA0 : (k20.pt t0).1 = 2 ∨ (k20.pt t0).1 = 3 ∨ (k20.pt t0).1 = 4) (hsz : t0.size ≤ YY)
    (hsem : P.Sem t) (hne : ¬ Emb t0 t) : (P.play (key20 (k20.pt t0))).Sem t := by
  have hI := INF_big
  unfold YY at hsz
  refine ⟨fun h3 => ?_, fun h4 => ?_, fun h2 => ?_⟩
  · obtain ⟨hp1, hy1, -, he⟩ := infoF3 ht h3
    have hs := hsem.1 h3
    unfold semB at hs ⊢
    rcases hA0 with h0 | h0 | h0
    · obtain ⟨hx1, hb0, hs0, he0⟩ := infoR20 ht0 h0
      rw [key20_ne4 (by omega)]
      rcases e : k20.pt t0 with ⟨i, x0, z⟩
      rw [e] at h0 hx1 hb0 hs0 he0; simp only at h0 hx1 hb0 hs0 he0; subst h0
      rw [bv_play2 hw hy1]
      have : (k20.pt t).2.1 < x0 := Classical.byContradiction fun hc => hne (Equiv.trans3 he0 he (R_le_F3 (by omega)))
      exact semMin hs this (by omega)
    · obtain ⟨hp0, hy0, hs0, he0⟩ := infoF3 ht0 h0
      rw [key20_ne4 (by omega)]
      rcases e : k20.pt t0 with ⟨i, p0, y0⟩
      rw [e] at h0 hp0 hy0 hs0 he0; simp only at h0 hp0 hy0 hs0 he0; subst h0
      rw [bv_play3 hw hy1]
      split
      · have : (k20.pt t).2.1 < p0 := Classical.byContradiction fun hc =>
          hne (Equiv.trans3 he0 he (F3_le_F3 (by omega) (by unfold YY at *; omega)))
        exact semMin hs this (by omega)
      · exact hs
    · rw [show key20 (k20.pt t0) = (4, (key20 (k20.pt t0)).2.1, (key20 (k20.pt t0)).2.2) by
        rcases e : key20 (k20.pt t0) with ⟨i, a, b⟩; have := key20_fst (k20.pt t0); rw [e] at this; simp at this
        rw [this, h0]]
      exact hs
  · obtain ⟨hr1, hrp, -, he⟩ := infoF4 ht h4
    have hs := hsem.2.1 h4
    unfold semD at hs ⊢
    generalize hk : key20 (k20.pt t) = kk at hr1 hrp he hs ⊢
    obtain ⟨i, hi, lo⟩ := kk
    simp only at hr1 hrp he hs ⊢
    rcases hA0 with h0 | h0 | h0
    · obtain ⟨hx1, hb0, hs0, he0⟩ := infoR20 ht0 h0
      rw [key20_ne4 (by omega)]
      rcases e : k20.pt t0 with ⟨i', x0, z⟩
      rw [e] at h0 hx1 hb0 hs0 he0; simp only at h0 hx1 hb0 hs0 he0; subst h0
      rw [dv_play2 hw hr1]
      have : hi < x0 := Classical.byContradiction fun hc => hne (Equiv.trans3 he0 he (R_le_F4 (by omega)))
      exact semMin hs this (by omega)
    · obtain ⟨hp0, hy0, hs0, he0⟩ := infoF3 ht0 h0
      rw [key20_ne4 (by omega)]
      rcases e : k20.pt t0 with ⟨i', p0, y0⟩
      rw [e] at h0 hp0 hy0 hs0 he0; simp only at h0 hp0 hy0 hs0 he0; subst h0
      rw [dv_play3 hw hr1]
      have k1 : y0 ≤ min lo YY + 1 → hi < p0 := fun hc => Classical.byContradiction fun hc' =>
        hne (Equiv.trans3 he0 he (F3_le_F4 (by omega) hr1 (Or.inl ⟨by omega, by unfold YY at hc; omega⟩)))
      have k2 : p0 ≤ min lo YY → hi < y0 - 1 := fun hc => Classical.byContradiction fun hc' =>
        hne (Equiv.trans3 he0 he (F3_le_F4 (by omega) hr1 (Or.inr ⟨by unfold YY at hc; omega, by omega⟩)))
      have hs1 : (if y0 ≤ min lo YY + 1 then min (P.dv lo) p0 else P.dv lo) = INF ∨
          hi < (if y0 ≤ min lo YY + 1 then min (P.dv lo) p0 else P.dv lo) := by
        split
        · exact semMin hs (k1 (by assumption)) (by omega)
        · exact hs
      split
      · exact semMin hs1 (k2 (by assumption)) (by omega)
      · exact hs1
    · obtain ⟨hr0, hrp0, hs0, he0⟩ := infoF4 ht0 h0
      rcases e : key20 (k20.pt t0) with ⟨i', p0, r0⟩
      have hk1 := key20_fst (k20.pt t0)
      rw [e] at hr0 hrp0 hs0 he0 hk1; simp only at hr0 hrp0 hs0 he0 hk1
      rw [h0] at hk1; subst hk1
      rw [dv_play4 hw hr1]
      split
      · have : hi < p0 := Classical.byContradiction fun hc =>
          hne (Equiv.trans3 he0 he (F4_le_F4 (by omega) (by unfold YY at *; omega)))
        exact semMin hs this (by omega)
      · exact hs
  · obtain ⟨hx1, -, -, he⟩ := infoR20 ht h2
    have hs := hsem.2.2 h2
    unfold semE at hs ⊢
    rcases hA0 with h0 | h0 | h0
    · obtain ⟨hx0, hb0, hs0, he0⟩ := infoR20 ht0 h0
      rw [key20_ne4 (by omega)]
      rcases e : k20.pt t0 with ⟨i', x0, z⟩
      rw [e] at h0 hx0 hb0 hs0 he0; simp only at h0 hx0 hb0 hs0 he0; subst h0
      rw [ex_play2]
      have : (k20.pt t).2.1 < x0 := Classical.byContradiction fun hc => hne (Equiv.trans3 he0 he (R_le_R (by omega)))
      exact semMin hs this (by omega)
    · rw [key20_ne4 (by omega)]
      rcases e : k20.pt t0 with ⟨i', p0, y0⟩
      rw [e] at h0; simp only at h0; subst h0
      exact hs
    · rw [show key20 (k20.pt t0) = (4, (key20 (k20.pt t0)).2.1, (key20 (k20.pt t0)).2.2) by
        rcases e : key20 (k20.pt t0) with ⟨i, a, b⟩; have := key20_fst (k20.pt t0); rw [e] at this; simp at this
        rw [this, h0]]
      exact hs

end Prof

namespace Prof

theorem legal_complete {P : Prof} {t0 : Tree} (ht0 : Alive o20 t0)
    (hA0 : (k20.pt t0).1 = 2 ∨ (k20.pt t0).1 = 3 ∨ (k20.pt t0).1 = 4) (hsem : P.Sem t0) {lim : Nat}
    (hsz : t0.size ≤ lim) (hlim : lim ≤ YY) : key20 (k20.pt t0) ∈ P.legal lim := by
  have hI := INF_big
  unfold YY at hlim
  unfold legal
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq]
  rcases hA0 with h0 | h0 | h0
  · obtain ⟨hx1, hb0, hs0, -⟩ := infoR20 ht0 h0
    have hs := hsem.2.2 h0
    unfold semE at hs
    rw [key20_ne4 (by omega)]
    right
    refine ⟨(k20.pt t0).2.1, by omega, ⟨hx1, by rcases hs with h | h <;> omega, by omega⟩, ?_⟩
    rcases e : k20.pt t0 with ⟨i, a, b⟩
    rw [e] at h0 hb0; simp only at h0 hb0 ⊢; rw [h0, hb0]
  · obtain ⟨hp1, hy1, hs0, -⟩ := infoF3 ht0 h0
    have hs := hsem.1 h0
    unfold semB at hs
    rw [key20_ne4 (by omega)]
    left; left
    refine ⟨(k20.pt t0).2.2, by omega, (k20.pt t0).2.1, by omega,
      ⟨hy1, hp1, by rcases hs with h | h <;> omega, by omega⟩, ?_⟩
    rcases e : k20.pt t0 with ⟨i, a, b⟩
    rw [e] at h0; simp only at h0 ⊢; rw [h0]
  · obtain ⟨hr1, hrp, hs0, -⟩ := infoF4 ht0 h0
    have hs := hsem.2.1 h0
    unfold semD at hs
    left; right
    refine ⟨(key20 (k20.pt t0)).2.2, by omega, (key20 (k20.pt t0)).2.1, by omega,
      ⟨hr1, hrp, by rcases hs with h | h <;> omega, by omega⟩, ?_⟩
    have hk1 := key20_fst (k20.pt t0)
    rcases e : key20 (k20.pt t0) with ⟨i, a, b⟩
    rw [e] at hk1; simp only at hk1 ⊢; rw [hk1, h0]

theorem zip_le : ∀ (l1 l2 : List Nat), (l1.zip l2).all (fun pq => decide (pq.1 ≤ pq.2)) = true →
    l1.length = l2.length → ∀ i d, l1.getD i d ≤ l2.getD i d
  | [], [], _, _, _, _ => Nat.le_refl _
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | a :: l1, b :: l2, hz, hl, i, d => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hz
    cases i with
    | zero => simpa using hz.1
    | succ i => simpa using zip_le l1 l2 hz.2 (by simpa using hl) i d

theorem semUp {v v' p : Nat} (h : v = INF ∨ p < v) (hle : v ≤ v') (hv' : v' ≤ INF) : v' = INF ∨ p < v' := by
  rcases h with h | h
  · left; omega
  · right; omega

theorem le_sem {P Q : Prof} (hle : P.le Q = true) (hQ : Q.WF) {t : Tree} (h : P.Sem t) : Q.Sem t := by
  simp only [le, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
  obtain ⟨⟨⟨⟨hlB, hlD⟩, hzB⟩, hzD⟩, hE⟩ := hle
  refine ⟨fun h3 => semUp (h.1 h3) (zip_le _ _ hzB hlB _ _) (hQ.iB _),
    fun h4 => semUp (h.2.1 h4) (zip_le _ _ hzD hlD _ _) (hQ.iD _), fun h2 => semUp (h.2.2 h2) hE hQ.iE⟩

theorem full_sem (t : Tree) : full.Sem t := by
  refine ⟨fun _ => Or.inl ?_, fun _ => Or.inl ?_, fun _ => Or.inl rfl⟩ <;>
  · simp only [bv, dv, full]
    rw [List.getD_eq_getElem?_getD]
    simp only [List.getElem?_replicate]
    split <;> rfl

end Prof
