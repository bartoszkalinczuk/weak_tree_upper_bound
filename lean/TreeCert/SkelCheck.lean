import TreeCert.Skel
import TreeCert.Bridge

/-!
# The generic skeleton check (computable part)

`caps o s C`: canonical capped chain vectors of shape `s` whose tree avoids `o`, enumerated with
pruning (a dead prefix with zeros kills all larger values). A `Box` fixes some coordinates and leaves
at most two free; `skelCheck` verifies that every capped vector of every possible shape is covered by a
box, that the boxes are well formed, and that the potential of their families is small.
-/

open Tree

def aliveB (o : List Tree) (t : Tree) : Bool := o.all fun f => !decEmb f t

/-- Values `v, v+1, …` (at most `fuel` of them) as long as `p` holds. -/
def upTo (p : Nat → Bool) : Nat → Nat → List Nat
  | _, 0 => []
  | v, fuel + 1 => if p v then v :: upTo p (v + 1) fuel else []

def capsGo (o : List Tree) (s : Shape) (C : Nat) : Nat → List Nat → List (List Nat)
  | 0, pre => [pre]
  | r + 1, pre => (upTo (fun v => aliveB o (build s (pre ++ [v] ++ List.replicate r 0))) 0 (C + 1)).flatMap
      fun v => capsGo o s C r (pre ++ [v])

def caps (o : List Tree) (s : Shape) (C : Nat) : List (List Nat) :=
  (capsGo o s C s.nv []).filter (canonB C s)

/-- Left-leg positions of the cherries `bin leaf leaf` (preorder, starting at `p`). -/
def legPairs : Shape → Nat → List Nat
  | .leaf, _ => []
  | .bin .leaf .leaf, p => [p + 1]
  | .bin l r, p => legPairs l (p + 1) ++ legPairs r (p + 1 + l.nv)

/-- A box: coordinates outside `fr` are fixed to `base` (below the cap), those in `fr` (at most two,
`base` 0 there) are free. -/
structure Box where
  shape : Shape
  base : List Nat
  fr : List Nat
deriving Repr, DecidableEq

def Box.off (b : Box) : Nat := b.shape.nv + b.base.sum - b.fr.length

def Box.isTri (b : Box) : Bool :=
  match b.fr with
  | [i, j] => j == i + 1 && (legPairs b.shape 0).contains i
  | _ => false

def Box.fspec (b : Box) : FSpec :=
  match b.fr.length with
  | 0 => ⟨.tok 1, 0⟩
  | 1 => ⟨.ray, b.off⟩
  | _ => if b.isTri then ⟨.tri, b.off⟩ else ⟨.quad, b.off⟩

/-- The capped vector `c` of shape `s` lies in the box. -/
def Box.matches (b : Box) (s : Shape) (c : List Nat) : Bool :=
  b.shape == s && c.length == b.base.length &&
    (List.range c.length).all fun j => b.fr.contains j || c.getD j 0 == b.base.getD j 0

def Box.wf (C : Nat) (b : Box) : Bool :=
  b.base.length == b.shape.nv && b.fr.length ≤ 2 && b.fr.Nodup &&
    (b.fr.all fun i => decide (i < b.shape.nv) && b.base.getD i 0 == 0) && b.base.all fun v => decide (v < C)

def deadAt (o : List Tree) (L : Nat) : Bool :=
  (shapesAll L).all fun s => !aliveB o (build s (zeros s))

def skelCovered (o : List Tree) (C L : Nat) (boxes : List Box) : Bool :=
  (List.range L).all fun n => (shapesAll n).all fun s =>
    !canonS s || (caps o s C).all fun c => boxes.any fun b => b.matches s c

def skelCheck (o : List Tree) (C L : Nat) (boxes : List Box) : Bool :=
  deadAt o L && skelCovered o C L boxes && boxes.all (Box.wf C) &&
    decide ((initSt (boxes.map Box.fspec)).phi 7 ≤ restBound)

/-! ## Generating the boxes (not verified; `skelCheck` checks the result) -/

partial def decompB (C d : Nat) (s : Shape) (g : List (List Nat)) (fixd forced : List Nat) : List Box :=
  let rest := (List.range d).filter fun i => !fixd.contains i
  let free := rest.filter fun i => g.any fun c => c.getD i 0 == C
  let vary := rest.filter fun i => !free.contains i && (g.map fun c => c.getD i 0).eraseDups.length > 1
  let c0 := g.headD []
  let mk (fr : List Nat) (c : List Nat) : Box :=
    ⟨s, (List.range d).map fun i => if fr.contains i then 0 else c.getD i 0, fr⟩
  if !vary.isEmpty then
    let i := vary.head!
    ((g.map fun c => c.getD i 0).eraseDups).flatMap fun v =>
      decompB C d s (g.filter fun c => c.getD i 0 == v) (fixd ++ [i]) forced
  else
    match free with
    | [] => g.map (mk [])
    | [i] => [mk [i] c0]
    | [i, j] =>
      if g.any fun c => c.getD i 0 == C && c.getD j 0 == C then [mk [i, j] c0]
      else
        let vj := ((g.filter fun c => c.getD i 0 == C).map fun c => c.getD j 0).eraseDups
        let vi := ((g.filter fun c => c.getD j 0 == C).map fun c => c.getD i 0).eraseDups
        let restv := g.filter fun c => !(vj.contains (c.getD j 0)) && !(vi.contains (c.getD i 0))
        vj.map (fun v => mk [i] ((g.filter fun c => c.getD j 0 == v).headD [])) ++
          vi.map (fun v => mk [j] ((g.filter fun c => c.getD i 0 == v).headD [])) ++ restv.map (mk [])
    | _ =>
      match free.filter fun i => !forced.contains i with
      | [] => []
      | i :: _ =>
        let below := ((g.filter fun c => c.getD i 0 < C).map fun c => c.getD i 0).eraseDups
        (below.flatMap fun v => decompB C d s (g.filter fun c => c.getD i 0 == v) (fixd ++ [i]) forced) ++
          decompB C d s (g.filter fun c => c.getD i 0 == C) fixd (forced ++ [i])

def genBoxes (o : List Tree) (C L : Nat) : List Box :=
  ((List.range L).flatMap shapesAll).flatMap fun s =>
    if canonS s then decompB C s.nv s (caps o s C) [] [] else []

/-- Drop token boxes whose vector also lies in a box with free chains (unverified helper). -/
def pruneBoxes (bx : List Box) : List Box :=
  bx.filter fun b => !(b.fr.isEmpty && bx.any fun b' => !b'.fr.isEmpty && b'.matches b.shape b.base)

/-! ## Soundness of the enumeration -/

theorem aliveB_iff (o : List Tree) (t : Tree) : aliveB o t = true ↔ Alive o t := by
  unfold aliveB Alive
  simp only [List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h f hf e; have := h f hf; rw [(decEmb_iff f t).mpr e] at this; simp at this
  · intro h f hf; cases e : decEmb f t
    · rfl
    · exact absurd ((decEmb_iff f t).mp e) (h f hf)

theorem Alive.of_emb {o : List Tree} {a b : Tree} (h : Alive o b) (e : Emb a b) : Alive o a :=
  fun f hf ef => h f hf (Emb.trans ef e)

theorem mem_upTo (p : Nat → Bool) : ∀ fuel start v, start ≤ v → v < start + fuel →
    (∀ u, start ≤ u → u ≤ v → p u = true) → v ∈ upTo p start fuel
  | 0, _, _, _, h2, _ => absurd h2 (by omega)
  | fuel + 1, start, v, h1, h2, hp => by
    rw [upTo, ite_eq_left (hp start (Nat.le_refl _) h1)]
    rcases Nat.lt_or_eq_of_le h1 with h | rfl
    · exact List.mem_cons_of_mem _ (mem_upTo p fuel (start + 1) v h (by omega)
        fun u hu1 hu2 => hp u (by omega) hu2)
    · exact List.mem_cons_self

theorem PLe.refl (l : List Nat) : PLe l l := ⟨rfl, fun _ => Nat.le_refl _⟩

theorem PLe.append {a a' b b' : List Nat} (h1 : PLe a a') (h2 : PLe b b') : PLe (a ++ b) (a' ++ b') := by
  refine ⟨by simp [h1.1, h2.1], fun i => ?_⟩
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < a.length
  · rw [List.getElem?_append_left hi, List.getElem?_append_left (h1.1 ▸ hi)]
    have := h1.2 i; simpa only [List.getD_eq_getElem?_getD] using this
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by rw [← h1.1]; omega), ← h1.1]
    have := h2.2 (i - a.length); simpa only [List.getD_eq_getElem?_getD] using this

theorem PLe.cons {a a' : List Nat} {x x' : Nat} (hx : x ≤ x') (h : PLe a a') : PLe (x :: a) (x' :: a') := by
  have := PLe.append (a := [x]) (a' := [x']) ⟨rfl, fun i => by cases i <;> simp [hx]⟩ h
  simpa using this

theorem PLe.zeros (w : List Nat) : PLe (List.replicate w.length 0) w :=
  ⟨by simp, fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> simp⟩

theorem capsGo_complete (o : List Tree) (s : Shape) (C : Nat) : ∀ r (pre w : List Nat), w.length = r →
    (∀ x ∈ w, x ≤ C) → Alive o (build s (pre ++ w)) → pre ++ w ∈ capsGo o s C r pre
  | 0, pre, w, hl, _, _ => by
    rw [List.length_eq_zero_iff.mp hl]; simp [capsGo]
  | r + 1, pre, w, hl, hC, ha => by
    obtain ⟨v, w', rfl⟩ : ∃ v w', w = v :: w' := by
      cases w with
      | nil => simp at hl
      | cons v w' => exact ⟨v, w', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [capsGo, List.mem_flatMap]
    refine ⟨v, mem_upTo _ (C + 1) 0 v (Nat.zero_le _) (by have := hC v (by simp); omega) fun u _ hu => ?_, ?_⟩
    · rw [aliveB_iff]
      refine ha.of_emb (emb_build s ?_)
      rw [List.append_assoc]
      exact PLe.append (PLe.refl pre) (by
        have := PLe.cons hu (hl ▸ PLe.zeros w')
        simpa using this)
    · have := capsGo_complete o s C r (pre ++ [v]) w' hl (fun x hx => hC x (by simp [hx]))
        (by simpa using ha)
      simpa using this

theorem capV_le (C : Nat) (ks : List Nat) : PLe (capV C ks) ks :=
  ⟨by simp [capV], fun i => by
    simp only [capV, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ks[i]? <;> simp [Nat.min_le_left]⟩

theorem headD_capV (C : Nat) (l : List Nat) : (capV C l).headD 0 = min (l.headD 0) C := by
  cases l <;> simp [capV]

theorem capV_capV (C : Nat) (l : List Nat) : capV C (capV C l) = capV C l := by
  simp [capV, List.map_map, Function.comp_def]

theorem canonB_capV (C : Nat) : ∀ (s : Shape) (ks : List Nat), canonB C s ks = true → canonB C s (capV C ks) = true
  | .leaf, _, _ => rfl
  | .bin l r, ks, h => by
    simp only [canonB, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    have et : (capV C ks).tail = capV C ks.tail := by cases ks <;> simp [capV]
    have e1 : (capV C ks).tail.take l.nv = capV C (ks.tail.take l.nv) := by
      rw [et]; simp [capV, List.map_take]
    have e2 : (capV C ks).tail.drop l.nv = capV C (ks.tail.drop l.nv) := by
      rw [et]; simp [capV, List.map_drop]
    rw [e1, e2]
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨⟨canonB_capV C l _ h1, canonB_capV C r _ h2⟩, ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inl h3
    · right
      split at h3
      · rw [ite_eq_left ‹_›, headD_capV, headD_capV]
        simp only [decide_eq_true_eq] at h3 ⊢
        omega
      · rw [ite_eq_right ‹_›, capV_capV, capV_capV]; exact h3

theorem caps_complete (o : List Tree) (s : Shape) (C : Nat) (ks : List Nat) (hl : ks.length = s.nv)
    (ha : Alive o (build s ks)) (hc : canonB C s ks = true) : capV C ks ∈ caps o s C := by
  unfold caps
  rw [List.mem_filter]
  refine ⟨?_, canonB_capV C s ks hc⟩
  have := capsGo_complete o s C s.nv [] (capV C ks) (by simp [capV, hl])
    (fun x hx => by simp only [capV, List.mem_map] at hx; obtain ⟨y, -, rfl⟩ := hx; omega)
    (by simpa using ha.of_emb (emb_build s (capV_le C ks)))
  simpa using this

/-! ## Boxes describe real trees -/

theorem sum_set_zero : ∀ (l : List Nat) (i : Nat), i < l.length → l.sum = (l.set i 0).sum + l.getD i 0
  | [], _, h => absurd h (by simp)
  | x :: l, 0, _ => by simp; omega
  | x :: l, i + 1, h => by
    simp only [List.set_cons_succ, List.sum_cons, List.getD_cons_succ]
    have := sum_set_zero l i (by simpa using h)
    omega

theorem getD_set_ne (l : List Nat) {i j : Nat} (h : i ≠ j) : (l.set i 0).getD j 0 = l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_set_eq (l : List Nat) (i : Nat) : (l.set i 0).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < l.length
  · rw [List.getElem?_set_self (by simpa using h)]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- Sum of a vector that agrees with `base` outside the free coordinates `fr` (where `base` is 0). -/
theorem sum_agree : ∀ (fr : List Nat) (ks base : List Nat), ks.length = base.length → fr.Nodup →
    (∀ i ∈ fr, i < ks.length ∧ base.getD i 0 = 0) → (∀ j, j ∉ fr → ks.getD j 0 = base.getD j 0) →
    ks.sum = base.sum + (fr.map fun i => ks.getD i 0).sum
  | [], ks, base, hl, _, _, ha => by
    have : ks = base := List.ext_getElem hl fun j h1 h2 => by
      have := ha j (by simp)
      rwa [List.getD_of_lt' 0 h1, List.getD_of_lt' 0 h2] at this
    subst this; simp
  | i :: fr, ks, base, hl, hnd, hfr, ha => by
    have hi := hfr i (by simp)
    have hni : i ∉ fr := (List.nodup_cons.mp hnd).1
    have ih := sum_agree fr (ks.set i 0) base (by simp [hl]) (List.nodup_cons.mp hnd).2
      (fun j hj => by
        have := hfr j (by simp [hj])
        exact ⟨by simp; exact this.1, this.2⟩)
      (fun j hj => by
        by_cases e : i = j
        · subst e; rw [getD_set_eq]; exact hi.2.symm
        · rw [getD_set_ne _ e]; exact ha j (by simp [hj]; exact Ne.symm e))
    have hmap : (fr.map fun j => (ks.set i 0).getD j 0) = fr.map fun j => ks.getD j 0 :=
      List.map_congr_left fun j hj => getD_set_ne _ (fun e => hni (e ▸ hj))
    rw [hmap] at ih
    rw [sum_set_zero ks i hi.1, ih]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem legPairs_bin {l r : Shape} (h : ¬(l = .leaf ∧ r = .leaf)) (p : Nat) :
    legPairs (.bin l r) p = legPairs l (p + 1) ++ legPairs r (p + 1 + l.nv) := by
  cases l <;> cases r <;> simp_all [legPairs]

theorem legPairs_shift : ∀ (s : Shape) (p : Nat), legPairs s p = (legPairs s 0).map (· + p)
  | .leaf, _ => rfl
  | .bin l r, p => by
    by_cases h : l = .leaf ∧ r = .leaf
    · obtain ⟨rfl, rfl⟩ := h; simp [legPairs]; omega
    · rw [legPairs_bin h, legPairs_bin h, legPairs_shift l (p + 1), legPairs_shift r (p + 1 + l.nv),
        legPairs_shift l (0 + 1), legPairs_shift r (0 + 1 + l.nv)]
      simp only [List.map_append, List.map_map, Function.comp_def]
      congr 2 <;> funext x <;> omega

theorem legPairs_lt : ∀ (s : Shape) (i : Nat), i ∈ legPairs s 0 → i + 1 < s.nv
  | .leaf, _, h => by simp [legPairs] at h
  | .bin l r, i, h => by
    by_cases hlr : l = .leaf ∧ r = .leaf
    · obtain ⟨rfl, rfl⟩ := hlr; simp [legPairs] at h; simp [Shape.nv]; omega
    · rw [legPairs_bin hlr, legPairs_shift l, legPairs_shift r] at h
      simp only [List.mem_append, List.mem_map] at h
      simp only [Shape.nv]
      rcases h with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · have := legPairs_lt l j hj; omega
      · have := legPairs_lt r j hj; omega

theorem getD_cons_append_left (k : Nat) (a b : List Nat) {j : Nat} (h : j < a.length) :
    (k :: (a ++ b)).getD (j + 1) 0 = a.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_append_left h]

theorem getD_cons_append_right (k : Nat) (a b : List Nat) (j : Nat) :
    (k :: (a ++ b)).getD (j + 1 + a.length) 0 = b.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [show j + 1 + a.length = (a.length + j) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega)]
  simp

theorem legs_ordered (C : Nat) : ∀ (s : Shape) (ks : List Nat), ks.length = s.nv → canonB C s ks = true →
    ∀ i ∈ legPairs s 0, ks.getD (i + 1) 0 ≤ ks.getD i 0
  | .leaf, _, _, _, i, hi => by simp [legPairs] at hi
  | .bin l r, ks, hl, hc, i, hi => by
    obtain ⟨k, rest, rfl⟩ : ∃ k rest, ks = k :: rest := by
      cases ks with
      | nil => simp [Shape.nv] at hl; omega
      | cons k rest => exact ⟨k, rest, rfl⟩
    have hsplit : rest = rest.take l.nv ++ rest.drop l.nv := (List.take_append_drop _ _).symm
    generalize ha : rest.take l.nv = a at hsplit
    generalize hb : rest.drop l.nv = b at hsplit
    subst hsplit
    have h1 := congrArg List.length ha
    have h2 := congrArg List.length hb
    simp only [List.length_take, List.length_drop, List.length_append] at h1 h2
    simp only [Shape.nv, List.length_cons, List.length_append] at hl
    have hal : a.length = l.nv := by omega
    have hbl : b.length = r.nv := by omega
    rw [canonB_bin C l r k a b hal] at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    by_cases hlr : l = .leaf ∧ r = .leaf
    · obtain ⟨rfl, rfl⟩ := hlr
      simp only [legPairs, List.mem_singleton] at hi
      subst hi
      simp only [bne_self_eq_false, Bool.false_eq_true, false_or, ite_true, decide_eq_true_eq] at c3
      obtain ⟨x, rfl⟩ : ∃ x, a = [x] := by match a, hal with | [x], _ => exact ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ : ∃ y, b = [y] := by match b, hbl with | [y], _ => exact ⟨y, rfl⟩
      simpa using c3
    · rw [legPairs_bin hlr, legPairs_shift l, legPairs_shift r] at hi
      simp only [List.mem_append, List.mem_map] at hi
      rcases hi with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · have hj1 := legPairs_lt l j hj
        rw [show j + 1 + 1 = (j + 1) + 1 from rfl, getD_cons_append_left k a b (by omega),
          getD_cons_append_left k a b (by omega)]
        exact legs_ordered C l a hal c1 j hj
      · have := legs_ordered C r b hbl c2 j hj
        rw [show j + (0 + 1 + l.nv) + 1 = (j + 1) + 1 + a.length by omega,
          show j + (0 + 1 + l.nv) = j + 1 + a.length by omega,
          getD_cons_append_right, getD_cons_append_right]
        exact this
