import TreeCert.Giroux
import TreeCert.Brooms
import TreeCert.Height2
import TreeCert.Spider
import TreeCert.Pyr3
import TreeCert.SkelModel
import TreeCert.PathSkel
import TreeCert.Op15
import TreeCert.Op11
import TreeCert.OpYC
import TreeCert.Op20

/-!
# tree(3) ≤ 3·2^48 − 8 (upper bound), assembly

The first three trees are dominated by one of the 97 listed openings (`opening_reduction`); for each
listed opening, every legal continuation has at most `restBound` trees (`opening_bound`).
`covered o` lists the openings proved; `all_covered` shows it is all 97.
-/

open Tree

/-- #9, #10, #28 and #30: paths played last. -/
def pathOps : List (List Tree) := [openings97.getD 9 [], openings97.getD 10 [], openings97.getD 28 [], openings97.getD 30 []]

def covered (o : List Tree) : Bool :=
  (decide (Tb ∈ o) && (decide (brm 0 4 ∈ o) || decide (brm 1 3 ∈ o) || decide (brm 2 2 ∈ o) ||
    decide (pth 4 ∈ o))) ||
  (decide (pth 3 ∈ o) && (decide (h2 [1, 1] ∈ o) || decide (h2 [0, 0, 0, 0] ∈ o) ||
    decide (h2 [1, 0, 0] ∈ o) || decide (h2 [2, 0] ∈ o))) ||
  (decide (brm 1 2 ∈ o) && (decide (sp [1, 1] ∈ o) || decide (sp [1, 0, 0] ∈ o) || decide (sp [2, 0] ∈ o))) ||
  decide (o = oV141) || decide (o = oP6) ||
  (decide (pth 3 ∈ o) && decide (h2 [3] ∈ o) && t3Cum.any fun t3 => decide (h2 t3 ∈ o)) ||
  (decide (brm 1 2 ∈ o) && decide (sp [3] ∈ o) && t3Cum.any fun t3 => decide (sp t3 ∈ o)) ||
  (decide (brm 1 2 ∈ o) && decide (sp [0, 0, 0, 0] ∈ o) && t3Legs.any fun t3 => decide (sp t3 ∈ o)) ||
  (decide (o ∈ skelOps) && decide (T1s ∈ o) && skelCheck o 6 7 (genBoxes o 6 7)) ||
  (decide (o ∈ pathOps) && decide (T1s ∈ o) && pathCheck o 6 7 (pruneBoxes (genBoxes o 6 7)) 0) ||
  decide (o = o13) || decide (o = o12) || decide (o = o17) || decide (o = o19) || decide (o = o15) || decide (o = o11) ||
    decide (o = o0) || decide (o = o1) || decide (o = o3) || decide (o = o20)

theorem covered_bound (o : List Tree) (hc : covered o = true) (seq : List Tree) (h : Continues o seq) :
    seq.length - 3 ≤ restBound := by
  simp only [covered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc, List.any_eq_true,
    and_assoc] at hc
  rcases hc with ⟨hb, h1 | h2 | h3 | h4⟩ | ⟨hh, h1 | h2 | h3 | h4⟩ | ⟨hs, h1 | h2 | h3⟩ | hv | hp |
    ⟨a1, a2, t3, ht3, a3⟩ | ⟨a1, a2, t3, ht3, a3⟩ | ⟨a1, a2, t3, ht3, a3⟩ | ⟨-, hT1, hsk⟩ | ⟨-, hT2, hpc⟩ | h13 | h12 | h17 | h19 | h15 | h11 | h0 | h1 | h3 | h20
  · exact bound_B1 o hb h1 seq h
  · exact bound_B2 o hb h2 seq h
  · exact bound_B3 o hb h3 seq h
  · exact bound_B4 o hb h4 seq h
  · exact bound_H1 o hh h1 seq h
  · exact bound_H2 o hh h2 seq h
  · exact bound_H3 o hh h3 seq h
  · exact bound_H4 o hh h4 seq h
  · exact bound_S1 o hs h1 seq h
  · exact bound_S2 o hs h2 seq h
  · exact bound_S3 o hs h3 seq h
  · subst hv; exact bound_V141 seq h
  · subst hp; exact bound_P6 seq h
  · exact bound_H5 o a1 a2 t3 ht3 a3 seq h
  · exact bound_S4 o a1 a2 t3 ht3 a3 seq h
  · exact bound_S5 o a1 a2 t3 ht3 a3 seq h
  · exact skel_bound o hT1 6 7 (by decide) _ hsk seq h
  · exact path_skel_bound o hT2 6 7 (by decide) _ 0 hpc seq h
  · subst h13; exact bound13 seq h
  · subst h12; exact bound12 seq h
  · subst h17; exact bound17 seq h
  · subst h19; exact bound19 seq h
  · subst h15; exact bound15 seq h
  · subst h11; exact bound11 seq h
  · subst h0; exact bound0 seq h
  · subst h1; exact bound1 seq h
  · subst h3; exact bound3 seq h
  · subst h20; exact bound20 seq h

theorem covered_count : (openings97.filter fun o => covered o).length = 97 := by native_decide

theorem all_covered : openings97.all covered = true := by native_decide

/-- Per-opening bounds: every opening is covered. -/
theorem opening_bound (o : List Tree) (ho : o ∈ openings97) (seq : List Tree)
    (h : Continues o seq) : seq.length - 3 ≤ restBound :=
  covered_bound o (List.all_eq_true.mp all_covered o ho) seq h

theorem rest_bound (seq : List Tree) (h : Bad 3 seq) (h3 : 3 ≤ seq.length) :
    seq.length - 3 ≤ restBound := by
  obtain ⟨o, ho, hdom⟩ := opening_reduction seq h h3
  refine opening_bound o ho seq ⟨fun i hi _ => h.1 i hi, fun i j hij hj _ => h.2 i j hij hj, ?_⟩
  intro x hx j hj h3j hxj
  obtain ⟨y, hy, hyx⟩ := hdom x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  simp only [List.length_take] at hi
  have := h.2 i j (by omega) hj
  simp only [List.getElem_take] at hyx
  exact this (Emb.trans hyx hxj)

theorem tree3_upper (seq : List Tree) (h : Bad 3 seq) : seq.length ≤ 3 * 2 ^ 48 - 8 := by
  by_cases h3 : 3 ≤ seq.length
  · have := rest_bound seq h h3
    unfold restBound at this
    omega
  · omega

