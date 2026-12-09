import TreeCert.Pyramid

/-!
# The 15 wide openings whose first two trees leave three-parameter families

* first tree `(((())))`, second `((()()()))`: children with at most two leaves; coordinates
  `cum3` of the sorted degree list.
* first tree `((()()))`, second `((((()))))`: legs with at most three vertices; `cum3` of the sorted
  leg list.
* first tree `((()()))`, second `(()()()())`: at most three legs; coordinates the leg lengths
  `x3` (vertices of each leg, 0 if missing).
The third tree `t3` gives the cut `(U, V, W)`.
-/

open Tree

theorem all_le_of_head {l : List Nat} (hs : l.Pairwise (· ≥ ·)) (k : Nat)
    (h : ∀ hl : 0 < l.length, l[0] ≤ k) : ∀ x ∈ l, x ≤ k := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := sorted_le hs (Nat.zero_le i) hi
  have := h (by omega)
  omega

theorem cum3_dom (l : List Nat) (h2 : ∀ x ∈ l, x ≤ 2) :
    cnt 2 l ≤ cnt 1 l ∧ cnt 1 l ≤ l.length ∧ 1 + l.length + l.sum = 1 + l.length + cnt 1 l + cnt 2 l := by
  refine ⟨cnt_le_cnt l (by omega), ?_, by rw [sum_le2 h2]; omega⟩
  have := cnt_le_cnt l (show 0 ≤ 1 by omega)
  rw [cnt_zero] at this; exact this

/-! ## Height 2, children with at most two leaves -/

noncomputable def modelH5 (o : List Tree) (hT : pth 3 ∈ o) (h2o : h2 [3] ∈ o) (t3 : List Nat)
    (h3 : h2 t3 ∈ o) (hs3 : t3.Pairwise (· ≥ ·)) (hb3 : ∀ x ∈ t3, x ≤ 2) (hU : 1 ≤ t3.length) : Model o :=
  have le2 : ∀ t, Alive o t → ∀ x ∈ sdeg t, x ≤ 2 := fun t ht =>
    all_le_of_head (sortD_sorted _) 2 fun hl => by
      obtain ⟨j, hj, hlt⟩ := not_dom hT ht h2o (show 1 ≤ (sdeg t).length from hl)
      simp only [List.length_cons, List.length_nil] at hj
      have : j = 0 := by omega
      subst this
      simp only [List.getElem_cons_zero] at hlt
      exact Nat.le_of_lt_succ hlt
  pyrModel o (fun t => cum3 (sdeg t)) t3.length (cnt 1 t3) (cnt 2 t3) hU
    (fun t ht => by
      obtain ⟨a, b, c⟩ := cum3_dom _ (le2 t ht)
      exact ⟨a, b, by rw [size_sdeg (ht _ hT)]; exact c⟩)
    (fun t t' ht ht' hu hv hw => Equiv.trans3 (equiv_sdeg (ht _ hT)) (equiv_sdeg (ht' _ hT))
      (emb_h2_prefix hu (prefix_of_cum3 (sortD_sorted _) (sortD_sorted _) (le2 t ht) hu hv hw)))
    (fun t ht => Classical.byContradiction fun hn => by
      simp only [cum3, not_or, Nat.not_lt] at hn
      exact ht _ h3 (Emb.trans (emb_h2_prefix hn.1 (prefix_of_cum3 hs3 (sortD_sorted _) hb3 hn.1 hn.2.1 hn.2.2))
        (equiv_sdeg (ht _ hT)).2.1))

/-! ## Spiders, legs with at most three vertices -/

noncomputable def modelS4 (o : List Tree) (hT : brm 1 2 ∈ o) (h2o : sp [3] ∈ o) (t3 : List Nat)
    (h3 : sp t3 ∈ o) (hs3 : t3.Pairwise (· ≥ ·)) (hb3 : ∀ x ∈ t3, x ≤ 2) (hU : 1 ≤ t3.length) : Model o :=
  have le2 : ∀ t, Alive o t → ∀ x ∈ sleg t, x ≤ 2 := fun t ht =>
    all_le_of_head (sortD_sorted _) 2 fun hl => by
      obtain ⟨j, hj, hlt⟩ := not_dom_sp hT ht h2o (show 1 ≤ (sleg t).length from hl)
      simp only [List.length_cons, List.length_nil] at hj
      have : j = 0 := by omega
      subst this
      simp only [List.getElem_cons_zero] at hlt
      exact Nat.le_of_lt_succ hlt
  pyrModel o (fun t => cum3 (sleg t)) t3.length (cnt 1 t3) (cnt 2 t3) hU
    (fun t ht => by
      obtain ⟨a, b, c⟩ := cum3_dom _ (le2 t ht)
      exact ⟨a, b, by rw [size_sleg (ht _ hT)]; exact c⟩)
    (fun t t' ht ht' hu hv hw => Equiv.trans3 (equiv_sleg (ht _ hT)) (equiv_sleg (ht' _ hT))
      (emb_sp_prefix hu (prefix_of_cum3 (sortD_sorted _) (sortD_sorted _) (le2 t ht) hu hv hw)))
    (fun t ht => Classical.byContradiction fun hn => by
      simp only [cum3, not_or, Nat.not_lt] at hn
      exact ht _ h3 (Emb.trans (emb_sp_prefix hn.1 (prefix_of_cum3 hs3 (sortD_sorted _) hb3 hn.1 hn.2.1 hn.2.2))
        (equiv_sleg (ht _ hT)).2.1))

/-! ## Spiders with at most three legs -/

def xi (l : List Nat) (i : Nat) : Nat := if i < l.length then l.getD i 0 + 1 else 0

def x3 (l : List Nat) : Nat × Nat × Nat := (xi l 0, xi l 1, xi l 2)

theorem x3_dom : ∀ {l : List Nat}, l.Pairwise (· ≥ ·) → l.length ≤ 3 →
    xi l 2 ≤ xi l 1 ∧ xi l 1 ≤ xi l 0 ∧ 1 + l.length + l.sum = 1 + xi l 0 + xi l 1 + xi l 2
  | [], _, _ => by simp [xi]
  | [a], _, _ => by simp [xi]; omega
  | [a, b], hs, _ => by
    have := List.rel_of_pairwise_cons hs (List.mem_singleton.mpr rfl)
    simp [xi]; omega
  | [a, b, c], hs, _ => by
    have h1 := List.rel_of_pairwise_cons hs (by simp : b ∈ [b, c])
    have h2 := List.rel_of_pairwise_cons (List.Pairwise.of_cons hs) (List.mem_singleton.mpr rfl)
    simp [xi]; omega
  | _ :: _ :: _ :: _ :: _, _, h => by simp at h

theorem x3_prefix : ∀ {l l' : List Nat}, l.length ≤ 3 → l'.length ≤ 3 → xi l 0 ≤ xi l' 0 →
    xi l 1 ≤ xi l' 1 → xi l 2 ≤ xi l' 2 →
    ∃ hl : l.length ≤ l'.length, ∀ i (hi : i < l.length), l[i] ≤ l'[i]'(by omega) := by
  intro l l' h h' h0 h1 h2
  have hlen : l.length ≤ l'.length := by
    unfold xi at h0 h1 h2
    by_cases a : 0 < l.length <;> by_cases b : 1 < l.length <;> by_cases c : 2 < l.length <;>
      by_cases a' : 0 < l'.length <;> by_cases b' : 1 < l'.length <;> by_cases c' : 2 < l'.length <;>
      simp only [a, b, c, a', b', c', ite_true, ite_false] at h0 h1 h2 <;> omega
  refine ⟨hlen, fun i hi => ?_⟩
  have g := fun (l : List Nat) (hi : i < l.length) => (List.getD_of_lt' (l := l) 0 hi).symm
  rw [g l hi, g l' (by omega)]
  unfold xi at h0 h1 h2
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [ite_eq_left hi, ite_eq_left (by omega)] at h0; omega
  · rw [ite_eq_left hi, ite_eq_left (by omega)] at h1; omega
  · rw [ite_eq_left hi, ite_eq_left (by omega)] at h2; omega

noncomputable def modelS5 (o : List Tree) (hT : brm 1 2 ∈ o) (h2o : sp [0, 0, 0, 0] ∈ o) (t3 : List Nat)
    (h3 : sp t3 ∈ o) (_hs3 : t3.Pairwise (· ≥ ·)) (hl3 : t3.length ≤ 3) (hU : 1 ≤ xi t3 0) : Model o :=
  have le3 : ∀ t, Alive o t → (sleg t).length ≤ 3 := fun t ht => Classical.byContradiction fun hn => by
    obtain ⟨j, hj, hlt⟩ := not_dom_sp hT ht h2o (by simp; omega)
    simp only [List.length_cons, List.length_nil] at hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp at hlt
  pyrModel o (fun t => x3 (sleg t)) (xi t3 0) (xi t3 1) (xi t3 2) hU
    (fun t ht => by
      obtain ⟨a, b, c⟩ := x3_dom (sortD_sorted (sLegs t)) (le3 t ht)
      exact ⟨a, b, by rw [size_sleg (ht _ hT)]; exact c⟩)
    (fun t t' ht ht' hu hv hw => by
      obtain ⟨hl, hp⟩ := x3_prefix (le3 t ht) (le3 t' ht') hu hv hw
      exact Equiv.trans3 (equiv_sleg (ht _ hT)) (equiv_sleg (ht' _ hT)) (emb_sp_prefix hl hp))
    (fun t ht => Classical.byContradiction fun hn => by
      simp only [x3, not_or, Nat.not_lt] at hn
      obtain ⟨hl, hp⟩ := x3_prefix hl3 (le3 t ht) hn.1 hn.2.1 hn.2.2
      exact ht _ h3 (Emb.trans (emb_sp_prefix hl hp) (equiv_sleg (ht _ hT)).2.1))

/-! ## Bounds -/

/-- Third trees (sorted lists) for the first two groups, and for spiders with at most three legs. -/
def t3Cum : List (List Nat) := [[0, 0, 0, 0, 0], [1, 0, 0, 0], [2, 0, 0], [1, 1, 0], [2, 1]]
def t3Legs : List (List Nat) := [[2, 0, 0], [1, 1, 0], [3, 0], [2, 1], [4]]

theorem t3Cum_ok : ∀ t3 ∈ t3Cum, t3.Pairwise (· ≥ ·) ∧ (∀ x ∈ t3, x ≤ 2) ∧ 1 ≤ t3.length := by decide
theorem t3Legs_ok : ∀ t3 ∈ t3Legs, t3.Pairwise (· ≥ ·) ∧ t3.length ≤ 3 ∧ 1 ≤ xi t3 0 := by decide

theorem t3Cum_phi : ∀ t3 ∈ t3Cum,
    (initSt (pyrFams t3.length (cnt 1 t3) (cnt 2 t3))).phi 7 ≤ restBound := by native_decide
theorem t3Legs_phi : ∀ t3 ∈ t3Legs,
    (initSt (pyrFams (xi t3 0) (xi t3 1) (xi t3 2))).phi 7 ≤ restBound := by native_decide

theorem bound_H5 (o : List Tree) (hT : pth 3 ∈ o) (h2o : h2 [3] ∈ o) (t3 : List Nat) (ht3 : t3 ∈ t3Cum)
    (h3 : h2 t3 ∈ o) (seq : List Tree) (h : Continues o seq) : seq.length - 3 ≤ restBound :=
  have ok := t3Cum_ok t3 ht3
  Nat.le_trans (model_bound (modelH5 o hT h2o t3 h3 ok.1 ok.2.1 ok.2.2) seq h) (t3Cum_phi t3 ht3)

theorem bound_S4 (o : List Tree) (hT : brm 1 2 ∈ o) (h2o : sp [3] ∈ o) (t3 : List Nat) (ht3 : t3 ∈ t3Cum)
    (h3 : sp t3 ∈ o) (seq : List Tree) (h : Continues o seq) : seq.length - 3 ≤ restBound :=
  have ok := t3Cum_ok t3 ht3
  Nat.le_trans (model_bound (modelS4 o hT h2o t3 h3 ok.1 ok.2.1 ok.2.2) seq h) (t3Cum_phi t3 ht3)

theorem bound_S5 (o : List Tree) (hT : brm 1 2 ∈ o) (h2o : sp [0, 0, 0, 0] ∈ o) (t3 : List Nat)
    (ht3 : t3 ∈ t3Legs) (h3 : sp t3 ∈ o) (seq : List Tree) (h : Continues o seq) : seq.length - 3 ≤ restBound :=
  have ok := t3Legs_ok t3 ht3
  Nat.le_trans (model_bound (modelS5 o hT h2o t3 h3 ok.1 ok.2.1 ok.2.2) seq h) (t3Legs_phi t3 ht3)
