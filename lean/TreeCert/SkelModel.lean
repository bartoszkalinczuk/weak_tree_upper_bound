import TreeCert.SkelCheck

/-!
# The generic skeleton bound

For an opening containing `(()()())`, if `skelCheck o C L boxes` holds then every continuation has
at most `restBound` trees: alive trees decompose canonically (`decomp`), their capped chain vectors
are enumerated (`caps_complete`), every such vector lies in a box (`skelCovered`), and boxes are
families of the bridge.
-/

open Tree
open Classical

noncomputable def skDec (C : Nat) (t : Tree) : Shape × List Nat :=
  if h : ¬ Emb T1s t then (Classical.choose (decomp C t h), Classical.choose (Classical.choose_spec (decomp C t h)))
  else (.leaf, [0])

theorem skDec_spec (C : Nat) {t : Tree} (h : ¬ Emb T1s t) :
    canonS (skDec C t).1 = true ∧ (skDec C t).2.length = (skDec C t).1.nv ∧
      canonB C (skDec C t).1 (skDec C t).2 = true ∧ Equiv t (build (skDec C t).1 (skDec C t).2) := by
  unfold skDec
  rw [dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec (decomp C t h))

def dummyBox : Box := ⟨.leaf, [], []⟩

def boxIdx (boxes : List Box) (s : Shape) (c : List Nat) : Nat := boxes.findIdx fun b => b.matches s c

noncomputable def skPt (C : Nat) (boxes : List Box) (t : Tree) : Pt :=
  let d := skDec C t
  let k := boxIdx boxes d.1 (capV C d.2)
  match (boxes.getD k dummyBox).fr with
  | [i] => (k, d.2.getD i 0 + 1, 0)
  | [i, j] => (k, d.2.getD i 0 + 1, d.2.getD j 0 + 1)
  | _ => (k, 0, 0)

/-- What a matching, well-formed box says about the real chain vector. -/
theorem box_agree {C : Nat} {b : Box} {s : Shape} {ks : List Nat} (hl : ks.length = s.nv)
    (hm : b.matches s (capV C ks) = true) (hw : b.wf C = true) :
    b.shape = s ∧ ks.length = b.base.length ∧ ∀ j, j ∉ b.fr → ks.getD j 0 = b.base.getD j 0 := by
  simp only [Box.matches, Box.wf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hm hw
  obtain ⟨⟨hs, hlen⟩, hall⟩ := hm
  obtain ⟨⟨⟨⟨hbl, -⟩, -⟩, -⟩, hbase⟩ := hw
  have hcl : (capV C ks).length = ks.length := by simp [capV]
  refine ⟨hs, by rw [← hcl, hlen], fun j hj => ?_⟩
  by_cases hjl : j < ks.length
  · rcases hall j (by rw [hcl]; exact hjl) with h | h
    · exact absurd h hj
    · have hbj : b.base.getD j 0 < C := by
        rw [List.getD_of_lt' 0 (by omega)]; exact hbase _ (List.getElem_mem _)
      have hc : (capV C ks).getD j 0 = min (ks.getD j 0) C := by
        simp only [capV, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases ks[j]? <;> simp
      omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]

theorem build_zeros_le (s : Shape) (ks : List Nat) (hl : ks.length = s.nv) :
    Emb (build s (zeros s)) (build s ks) :=
  emb_build s (by unfold zeros; rw [← hl]; exact PLe.zeros ks)

/-- The box of an allowed tree exists. -/
theorem skel_cover {o : List Tree} (hT : T1s ∈ o) {C L : Nat} (hL : 1 ≤ L) {boxes : List Box}
    (hdead : deadAt o L = true) (hcov : skelCovered o C L boxes = true) {t : Tree} (ht : Alive o t) :
    boxIdx boxes (skDec C t).1 (capV C (skDec C t).2) < boxes.length ∧
      ∃ h : boxIdx boxes (skDec C t).1 (capV C (skDec C t).2) < boxes.length,
        (boxes[boxIdx boxes (skDec C t).1 (capV C (skDec C t).2)]'h).matches (skDec C t).1
          (capV C (skDec C t).2) = true := by
  obtain ⟨hcs, hl, hcb, he⟩ := skDec_spec C (ht _ hT)
  generalize (skDec C t).1 = s at hcs hl hcb he ⊢
  generalize (skDec C t).2 = ks at hcs hl hcb he ⊢
  have hab : Alive o (build s ks) := ht.of_emb he.2.1
  -- the shape has fewer than `L` leaves
  have hnl : s.nl < L := by
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨s', hs', he'⟩ := prune s L hL (by omega)
    have ha' : Alive o (build s' (zeros s')) :=
      hab.of_emb (Emb.trans he' (build_zeros_le s ks hl))
    unfold deadAt at hdead
    rw [List.all_eq_true] at hdead
    have := hdead s' (hs' ▸ mem_shapesAll s')
    rw [(aliveB_iff o _).mpr ha'] at this
    simp at this
  have hc := caps_complete o s C ks hl hab hcb
  unfold skelCovered at hcov
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true] at hcov
  rcases hcov s.nl hnl s (mem_shapesAll s) with h | h
  · rw [hcs] at h; simp at h
  · have hex := h _ hc
    have hlt := List.findIdx_lt_length_of_exists (p := fun (b : Box) => b.matches s (capV C ks)) (by simpa using hex)
    exact ⟨hlt, hlt, List.findIdx_getElem (w := hlt)⟩

/-- Everything known about the point of an allowed tree. -/
structure SkInfo (C : Nat) (boxes : List Box) (t : Tree) (b : Box) (k : Nat) (s : Shape) (ks : List Nat) : Prop where
  hk : k < boxes.length
  hb : boxes[k]'hk = b
  hs : (skDec C t).1 = s
  hks : (skDec C t).2 = ks
  hidx : boxIdx boxes s (capV C ks) = k
  len : ks.length = s.nv
  canon : canonB C s ks = true
  equiv : Equiv t (build s ks)
  shape : b.shape = s
  baselen : b.base.length = s.nv
  agree : ∀ j, j ∉ b.fr → ks.getD j 0 = b.base.getD j 0
  frlen : b.fr.length ≤ 2
  nodup : b.fr.Nodup
  frok : ∀ i ∈ b.fr, i < s.nv ∧ b.base.getD i 0 = 0

theorem skInfo {o : List Tree} (hT : T1s ∈ o) {C L : Nat} (hL : 1 ≤ L) {boxes : List Box}
    (hdead : deadAt o L = true) (hcov : skelCovered o C L boxes = true) (hwf : boxes.all (Box.wf C) = true)
    {t : Tree} (ht : Alive o t) :
    ∃ b k s ks, SkInfo C boxes t b k s ks := by
  obtain ⟨hcs, hl, hcb, he⟩ := skDec_spec C (ht _ hT)
  obtain ⟨-, hk, hm⟩ := skel_cover hT hL hdead hcov ht
  have hw : Box.wf C (boxes[boxIdx boxes (skDec C t).1 (capV C (skDec C t).2)]'hk) = true :=
    List.all_eq_true.mp hwf _ (List.getElem_mem hk)
  obtain ⟨hsh, hlen, hag⟩ := box_agree hl hm hw
  simp only [Box.wf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨hbl, hfl⟩, hnd⟩, hfr⟩, -⟩ := hw
  refine ⟨_, _, _, _, ⟨hk, rfl, rfl, rfl, rfl, hl, hcb, he, hsh, by rw [hbl, hsh], hag, hfl,
    by simpa using hnd, fun i hi => ?_⟩⟩
  have := hfr i hi
  exact ⟨hsh ▸ this.1, this.2⟩

theorem skPt_eq {C : Nat} {boxes : List Box} {t : Tree} {b : Box} {k : Nat} {s : Shape} {ks : List Nat}
    (h : SkInfo C boxes t b k s ks) :
    skPt C boxes t = match b.fr with
      | [i] => (k, ks.getD i 0 + 1, 0)
      | [i, j] => (k, ks.getD i 0 + 1, ks.getD j 0 + 1)
      | _ => (k, 0, 0) := by
  unfold skPt
  simp only [h.hs, h.hks, h.hidx]
  rw [List.getD_of_lt' dummyBox h.hk, h.hb]

theorem fams_getD {boxes : List Box} {k : Nat} (hk : k < boxes.length) :
    (boxes.map Box.fspec).getD k dfltFam = (boxes[k]'hk).fspec := by
  rw [List.getD_of_lt' dfltFam (by simpa using hk)]; simp

theorem SkInfo.size {C : Nat} {boxes : List Box} {t : Tree} {b : Box} {k : Nat} {s : Shape} {ks : List Nat}
    (h : SkInfo C boxes t b k s ks) :
    t.size = s.nv + b.base.sum + (b.fr.map fun i => ks.getD i 0).sum := by
  rw [h.equiv.2.2, size_build s ks h.len,
    sum_agree b.fr ks b.base (by rw [h.len, h.baselen]) h.nodup
      (fun i hi => ⟨by rw [h.len]; exact (h.frok i hi).1, (h.frok i hi).2⟩) h.agree]
  omega

theorem SkInfo.inFam {C : Nat} {boxes : List Box} {t : Tree} {b : Box} {k : Nat} {s : Shape} {ks : List Nat}
    (h : SkInfo C boxes t b k s ks) :
    InFam ((boxes.map Box.fspec).getD (skPt C boxes t).1 dfltFam) (skPt C boxes t) t.size := by
  rw [skPt_eq h, h.size]
  have hnv := Shape.nv_pos s
  have hfs : (boxes.map Box.fspec).getD k dfltFam = b.fspec := by rw [fams_getD h.hk, h.hb]
  have hfl := h.frlen
  have hnd := h.nodup
  have hok := h.frok
  unfold Box.fspec Box.off at *
  generalize hfr : b.fr = fr at hfl hnd hok hfs ⊢
  have hsh := h.shape
  match fr, hfl, hnd, hok with
  | [], _, _, _ =>
    simp only at hfs ⊢; rw [hfs]; exact ⟨Nat.zero_lt_one, rfl⟩
  | [i], _, _, _ =>
    simp only [List.length_singleton] at hfs ⊢; rw [hfs]
    refine ⟨Nat.succ_pos _, rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_singleton, hsh]
    omega
  | [i, j], _, hnd, hok =>
    simp only [List.length_cons, List.length_nil] at hfs ⊢
    have hi := (hok i (by simp)).1
    have hj := (hok j (by simp)).1
    have hij : i ≠ j := by simpa using hnd
    have h2 : 2 ≤ s.nv := by omega
    by_cases ht : b.isTri
    · rw [if_pos ht] at hfs; rw [hfs]
      unfold Box.isTri at ht
      rw [hfr] at ht
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at ht
      obtain ⟨rfl, hleg⟩ := ht
      have := legs_ordered C s ks h.len h.canon i (hsh ▸ hleg)
      refine ⟨Nat.succ_pos _, show ks.getD (i + 1) 0 + 1 ≤ ks.getD i 0 + 1 by omega, ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil, hsh]
      omega
    · rw [if_neg ht] at hfs; rw [hfs]
      refine ⟨Nat.succ_pos _, Nat.succ_pos _, ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil, hsh]
      omega
  | _ :: _ :: _ :: _, hfl, _, _ => simp at hfl

theorem skPt_fst {C : Nat} {boxes : List Box} {t : Tree} {b : Box} {k : Nat} {s : Shape} {ks : List Nat}
    (h : SkInfo C boxes t b k s ks) : (skPt C boxes t).1 = k := by
  rw [skPt_eq h]; split <;> rfl

theorem SkInfo.ord {C : Nat} {boxes : List Box} {t t' : Tree} {b b' : Box} {k k' : Nat} {s s' : Shape}
    {ks ks' : List Nat} (h : SkInfo C boxes t b k s ks) (h' : SkInfo C boxes t' b' k' s' ks')
    (hi : (skPt C boxes t).1 = (skPt C boxes t').1)
    (hle : PtLe ((boxes.map Box.fspec).getD (skPt C boxes t).1 dfltFam) (skPt C boxes t) (skPt C boxes t')) :
    Emb t t' := by
  rw [skPt_fst h, skPt_fst h'] at hi
  subst hi
  have hbb : b = b' := h.hb.symm.trans h'.hb
  subst hbb
  have hss : s = s' := h.shape.symm.trans h'.shape
  subst hss
  rw [skPt_fst h, fams_getD h.hk, h.hb, skPt_eq h, skPt_eq h'] at hle
  have hfl := h.frlen
  -- pointwise order of the chain vectors
  have key : ∀ j, j ∈ b.fr → ks.getD j 0 ≤ ks'.getD j 0 := by
    unfold Box.fspec at hle
    generalize hfr : b.fr = fr at hle hfl ⊢
    match fr, hfl with
    | [], _ => intro j hj; simp at hj
    | [i], _ =>
      simp only [List.length_singleton, PtLe] at hle
      intro j hj; simp at hj; subst hj; omega
    | [i, i2], _ =>
      simp only [List.length_cons, List.length_nil] at hle
      have hle' : ks.getD i 0 + 1 ≤ ks'.getD i 0 + 1 ∧ ks.getD i2 0 + 1 ≤ ks'.getD i2 0 + 1 := by
        split at hle <;> exact hle
      intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega
    | _ :: _ :: _ :: _, hfl => simp at hfl
  have hp : PLe ks ks' := ⟨by rw [h.len, h'.len], fun j => by
    by_cases hj : j ∈ b.fr
    · exact key j hj
    · rw [h.agree j hj, h'.agree j hj]; exact Nat.le_refl _⟩
  exact Equiv.trans3 h.equiv h'.equiv (emb_build s hp)

noncomputable def skelModel (o : List Tree) (hT : T1s ∈ o) (C L : Nat) (hL : 1 ≤ L) (boxes : List Box)
    (hdead : deadAt o L = true) (hcov : skelCovered o C L boxes = true)
    (hwf : boxes.all (Box.wf C) = true) : Model o where
  fams := boxes.map Box.fspec
  pt := skPt C boxes
  in_fam t ht := by
    obtain ⟨b, k, s, ks, h⟩ := skInfo hT hL hdead hcov hwf ht
    exact h.inFam
  ord t t' ht ht' hi hle := by
    obtain ⟨b, k, s, ks, h⟩ := skInfo hT hL hdead hcov hwf ht
    obtain ⟨b', k', s', ks', h'⟩ := skInfo hT hL hdead hcov hwf ht'
    exact h.ord h' hi hle

/-- The generic skeleton bound. -/
theorem skel_bound (o : List Tree) (hT : T1s ∈ o) (C L : Nat) (hL : 1 ≤ L) (boxes : List Box)
    (hc : skelCheck o C L boxes = true) (seq : List Tree) (h : Continues o seq) :
    seq.length - 3 ≤ restBound := by
  unfold skelCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hdead, hcov⟩, hwf⟩, hphi⟩ := hc
  exact Nat.le_trans (model_bound (skelModel o hT C L hL boxes hdead hcov hwf) seq h) hphi

/-- The 24 generic openings (indices into `openings97`). -/
def skelIdx : List Nat := [2, 4, 5, 6, 7, 16, 18, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39]

def skelOps : List (List Tree) := skelIdx.map fun i => openings97.getD i []
