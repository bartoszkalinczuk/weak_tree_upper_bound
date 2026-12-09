import TreeCert.Spider

/-!
# Three-parameter families cut by a third tree ("pyramids")

Trees described by `u ≥ v ≥ w ≥ 0` with size `1 + u + v + w`, coordinatewise order implying
embedding, and a third tree forcing `u < U ∨ v < V ∨ w < W`. Families: free trees (`u < U`), for
each `w = c < W` a triangle in `(u, v)` (for `c = 0`: a ray for `v = 0` and a triangle for `v ≥ 1`),
and for `w ≥ W`, `v < V` a ray in `u` for each `(v, w)`.
-/

open Tree

def pairsVW (V W : Nat) : List (Nat × Nat) :=
  (List.range V).flatMap fun c => (List.range (c + 1)).filterMap fun d => if W ≤ d then some (c, d) else none

theorem mem_pairsVW {V W c d : Nat} : (c, d) ∈ pairsVW V W ↔ c < V ∧ d ≤ c ∧ W ≤ d := by
  unfold pairsVW
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨c', hc, d', hd, hW, rfl, rfl⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨c, h1, d, by omega, h3, rfl, rfl⟩

def toksU (U : Nat) : List (Nat × Nat × Nat) :=
  (List.range U).flatMap fun u => (List.range (u + 1)).flatMap fun v => (List.range (v + 1)).map fun w => (u, v, w)

theorem mem_toksU {U u v w : Nat} : (u, v, w) ∈ toksU U ↔ u < U ∧ v ≤ u ∧ w ≤ v := by
  unfold toksU
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨u', hu, v', hv, w', hw, rfl, rfl, rfl⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨u, h1, v, by omega, w, by omega, rfl, rfl, rfl⟩

def sliceFams (W : Nat) : List FSpec :=
  if W = 0 then [] else [⟨.ray, 1⟩, ⟨.tri, 1⟩] ++ (List.range (W - 1)).map (fun j => ⟨.tri, 3 * (j + 1) - 1⟩)

def pyrFams (U V W : Nat) : List FSpec :=
  [⟨.tok (toksU U).length, 0⟩] ++ sliceFams W ++ (pairsVW V W).map fun p => ⟨.ray, 2 * p.1 + p.2⟩

theorem idxOf_inj {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (e : l.idxOf x = l.idxOf y) : x = y := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
  simp only [e] at h1
  rw [← h1, h2]

theorem getD_app {α : Type} (A B : List α) (d : α) (k : Nat) : (A ++ B).getD (A.length + k) d = B.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem getD_app_left {α : Type} (A B : List α) (d : α) {k : Nat} (h : k < A.length) :
    (A ++ B).getD k d = A.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem pyr_tok (U V W : Nat) : (pyrFams U V W).getD 0 dfltFam = ⟨.tok (toksU U).length, 0⟩ := rfl

theorem sliceFams_len (W : Nat) (hW : 1 ≤ W) : (sliceFams W).length = W + 1 := by
  unfold sliceFams; rw [ite_eq_right (by omega)]; simp; omega

theorem pyr_slice (U V W : Nat) (hW : 1 ≤ W) (i : Nat) (hi : i < W + 1) :
    (pyrFams U V W).getD (1 + i) dfltFam =
      if i = 0 then ⟨.ray, 1⟩ else if i = 1 then ⟨.tri, 1⟩ else ⟨.tri, 3 * (i - 1) - 1⟩ := by
  unfold pyrFams
  rw [List.append_assoc, show 1 + i = [(⟨.tok (toksU U).length, 0⟩ : FSpec)].length + i from rfl, getD_app,
    getD_app_left _ _ _ (by rw [sliceFams_len W hW]; exact hi)]
  unfold sliceFams
  rw [ite_eq_right (by omega)]
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | h2
  · rfl
  · rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [show i = [(⟨.ray, 1⟩ : FSpec), ⟨.tri, 1⟩].length + (i - 2) by simp; omega, getD_app]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show i - 2 < W - 1 by omega)]
    simp only [Option.map_some, Option.getD_some, List.length_cons, List.length_nil]
    congr 2
    omega

theorem pyr_ray (U V W : Nat) {p : Nat × Nat} (hp : p ∈ pairsVW V W) :
    (pyrFams U V W).getD (1 + (sliceFams W).length + (pairsVW V W).idxOf p) dfltFam = ⟨.ray, 2 * p.1 + p.2⟩ := by
  unfold pyrFams
  rw [show 1 + (sliceFams W).length = ([(⟨.tok (toksU U).length, 0⟩ : FSpec)] ++ sliceFams W).length by
      simp [Nat.add_comm],
    getD_app]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hp), List.getElem_idxOf]
  rfl

def pyrPt (U V W : Nat) (p : Nat × Nat × Nat) : Pt :=
  if p.1 < U then (0, (toksU U).idxOf p, 0)
  else if p.2.2 < W then
    (if p.2.2 = 0 then (if p.2.1 = 0 then (1, p.1, 0) else (2, p.1, p.2.1))
     else (2 + p.2.2, p.1 - p.2.2 + 1, p.2.1 - p.2.2 + 1))
  else (1 + (sliceFams W).length + (pairsVW V W).idxOf (p.2.1, p.2.2), p.1 - p.2.1 + 1, 0)

theorem pyrPt_in (U V W u v w : Nat) (hU : 1 ≤ U) (hwv : w ≤ v) (hvu : v ≤ u)
    (hcut : u < U ∨ v < V ∨ w < W) :
    InFam ((pyrFams U V W).getD (pyrPt U V W (u, v, w)).1 dfltFam) (pyrPt U V W (u, v, w)) (1 + u + v + w) := by
  unfold pyrPt
  simp only
  by_cases hu : u < U
  · rw [ite_eq_left hu, pyr_tok]
    exact ⟨List.idxOf_lt_length_of_mem (mem_toksU.mpr ⟨hu, hvu, hwv⟩), rfl⟩
  rw [ite_eq_right hu]
  by_cases hw : w < W
  · rw [ite_eq_left hw]
    have hW : 1 ≤ W := by omega
    by_cases h0 : w = 0
    · subst h0
      rw [ite_eq_left rfl]
      by_cases hv : v = 0
      · subst hv
        rw [ite_eq_left rfl, show (1 : Nat) = 1 + 0 from rfl, pyr_slice U V W hW 0 (by omega)]
        show 1 ≤ u ∧ 0 = 0 ∧ 1 + u + 0 + 0 = 1 + u
        omega
      · rw [ite_eq_right hv, show (2 : Nat) = 1 + 1 from rfl, pyr_slice U V W hW 1 (by omega)]
        show 1 ≤ v ∧ v ≤ u ∧ 1 + u + v + 0 = 1 + u + v
        omega
    · rw [ite_eq_right h0, show 2 + w = 1 + (w + 1) by omega, pyr_slice U V W hW (w + 1) (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      show 1 ≤ v - w + 1 ∧ v - w + 1 ≤ u - w + 1 ∧ 1 + u + v + w = 3 * (w + 1 - 1) - 1 + (u - w + 1) + (v - w + 1)
      omega
  · rw [ite_eq_right hw]
    have hp : (v, w) ∈ pairsVW V W := mem_pairsVW.mpr ⟨by omega, hwv, by omega⟩
    rw [pyr_ray U V W hp]
    show 1 ≤ u - v + 1 ∧ 0 = 0 ∧ 1 + u + v + w = 2 * v + w + (u - v + 1)
    omega

theorem sliceFams_len_le (W : Nat) : (sliceFams W).length ≤ W + 1 := by
  unfold sliceFams; split <;> simp; omega

theorem pyrPt_ord (U V W u v w u' v' w' : Nat) (_hU : 1 ≤ U) (hwv : w ≤ v) (hvu : v ≤ u)
    (hwv' : w' ≤ v') (hvu' : v' ≤ u') (hcut : u < U ∨ v < V ∨ w < W) (hcut' : u' < U ∨ v' < V ∨ w' < W)
    (hi : (pyrPt U V W (u, v, w)).1 = (pyrPt U V W (u', v', w')).1)
    (hle : PtLe ((pyrFams U V W).getD (pyrPt U V W (u, v, w)).1 dfltFam) (pyrPt U V W (u, v, w))
      (pyrPt U V W (u', v', w'))) : u ≤ u' ∧ v ≤ v' ∧ w ≤ w' := by
  have hsl := sliceFams_len_le W
  unfold pyrPt at hi hle
  simp only at hi hle
  by_cases hu : u < U <;> by_cases hu' : u' < U <;> simp only [hu, hu', ite_true, ite_false] at hi hle
  · -- two free trees: equal points
    rw [pyr_tok] at hle
    obtain ⟨e, -⟩ := hle
    have := idxOf_inj (mem_toksU.mpr ⟨hu, hvu, hwv⟩) (mem_toksU.mpr ⟨hu', hvu', hwv'⟩) e
    simp only [Prod.mk.injEq] at this
    omega
  · by_cases hw' : w' < W <;> simp only [hw', ite_true, ite_false] at hi
    · split at hi <;> (try split at hi) <;> simp at hi <;> omega
    · omega
  · by_cases hw : w < W <;> simp only [hw, ite_true, ite_false] at hi
    · split at hi <;> (try split at hi) <;> simp at hi <;> omega
    · omega
  · have hW1 : ∀ x, x < W → 1 ≤ W := fun x h => by omega
    by_cases hw : w < W <;> by_cases hw' : w' < W <;> simp only [hw, hw', ite_true, ite_false] at hi hle
    · -- both in slices
      have hW := hW1 w hw
      by_cases h0 : w = 0 <;> by_cases h0' : w' = 0 <;> simp only [h0, h0', ite_true, ite_false] at hi hle
      · subst h0; subst h0'
        by_cases hv : v = 0 <;> by_cases hv' : v' = 0 <;> simp only [hv, hv', ite_true, ite_false] at hi hle
        · rw [show (1 : Nat) = 1 + 0 from rfl, pyr_slice U V W hW 0 (by omega)] at hle
          simp only [ite_true, PtLe] at hle; omega
        · simp at hi
        · simp at hi
        · rw [show (2 : Nat) = 1 + 1 from rfl, pyr_slice U V W hW 1 (by omega)] at hle
          simp only [PtLe] at hle; simp at hle; omega
      · split at hi <;> simp at hi <;> omega
      · split at hi <;> simp at hi <;> omega
      · have hww : w = w' := by omega
        subst hww
        rw [show 2 + w = 1 + (w + 1) by omega, pyr_slice U V W hW (w + 1) (by omega)] at hle
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hle
        simp only [PtLe] at hle
        omega
    · have := sliceFams_len W (by omega)
      split at hi <;> (try split at hi) <;> simp at hi <;> omega
    · have := sliceFams_len W (by omega)
      split at hi <;> (try split at hi) <;> simp at hi <;> omega
    · -- both rays: equal `(v, w)`
      have hp : (v, w) ∈ pairsVW V W := mem_pairsVW.mpr ⟨by omega, hwv, by omega⟩
      have hp' : (v', w') ∈ pairsVW V W := mem_pairsVW.mpr ⟨by omega, hwv', by omega⟩
      have e := idxOf_inj hp hp' (by omega)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [pyr_ray U V W hp] at hle
      simp only [PtLe] at hle
      omega

noncomputable def pyrModel (o : List Tree) (tri3 : Tree → Nat × Nat × Nat) (U V W : Nat) (hU : 1 ≤ U)
    (hdom : ∀ t, Alive o t → (tri3 t).2.2 ≤ (tri3 t).2.1 ∧ (tri3 t).2.1 ≤ (tri3 t).1 ∧
      t.size = 1 + (tri3 t).1 + (tri3 t).2.1 + (tri3 t).2.2)
    (hord : ∀ t t', Alive o t → Alive o t' → (tri3 t).1 ≤ (tri3 t').1 → (tri3 t).2.1 ≤ (tri3 t').2.1 →
      (tri3 t).2.2 ≤ (tri3 t').2.2 → Emb t t')
    (hcut : ∀ t, Alive o t → (tri3 t).1 < U ∨ (tri3 t).2.1 < V ∨ (tri3 t).2.2 < W) : Model o where
  fams := pyrFams U V W
  pt t := pyrPt U V W (tri3 t)
  in_fam t ht := by
    obtain ⟨h1, h2, h3⟩ := hdom t ht
    have hc := hcut t ht
    rcases e : tri3 t with ⟨u, v, w⟩
    rw [e] at h1 h2 h3 hc
    rw [h3]
    exact pyrPt_in U V W u v w hU h1 h2 hc
  ord t t' ht ht' hi hle := by
    obtain ⟨h1, h2, -⟩ := hdom t ht
    obtain ⟨h1', h2', -⟩ := hdom t' ht'
    have hc := hcut t ht
    have hc' := hcut t' ht'
    have := pyrPt_ord U V W _ _ _ _ _ _ hU h1 h2 h1' h2' hc hc' hi hle
    exact hord t t' ht ht' this.1 this.2.1 this.2.2

/-! ## Counting entries of decreasing lists -/

def cnt (k : Nat) (l : List Nat) : Nat := (l.filter fun x => decide (k ≤ x)).length

theorem cnt_cons (k x : Nat) (l : List Nat) : cnt k (x :: l) = cnt k l + (if k ≤ x then 1 else 0) := by
  unfold cnt; by_cases h : k ≤ x <;> simp [h]

/-- In a decreasing list, `k ≤ l[i]` exactly for the first `cnt k l` positions. -/
theorem ge_iff_cnt : ∀ {l : List Nat}, l.Pairwise (· ≥ ·) → ∀ k i (hi : i < l.length), (k ≤ l[i] ↔ i < cnt k l)
  | [], _, _, i, hi => absurd hi (by simp)
  | x :: r, hs, k, i, hi => by
    rw [cnt_cons]
    have ih := ge_iff_cnt (List.Pairwise.of_cons hs)
    by_cases hk : k ≤ x
    · rw [ite_eq_left hk]
      cases i with
      | zero => simp; omega
      | succ j =>
        simp only [List.getElem_cons_succ]
        have := ih k j (by simpa using hi)
        omega
    · rw [ite_eq_right hk]
      have hz : ∀ y ∈ r, ¬ k ≤ y := fun y hy h => hk (Nat.le_trans h (List.rel_of_pairwise_cons hs hy))
      have : cnt k r = 0 := by
        unfold cnt; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; simpa using hz
      rw [this]
      cases i with
      | zero => simp [hk]
      | succ j => simp only [List.getElem_cons_succ]; have := hz _ (List.getElem_mem (by simpa using hi)); simp [this]

theorem cnt_le_cnt (l : List Nat) {k k' : Nat} (h : k ≤ k') : cnt k' l ≤ cnt k l := by
  induction l with
  | nil => simp [cnt]
  | cons x l ih => rw [cnt_cons, cnt_cons]; split <;> split <;> omega

theorem cnt_zero (l : List Nat) : cnt 0 l = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [cnt_cons, ih]; simp

theorem sum_le2 : ∀ {l : List Nat}, (∀ x ∈ l, x ≤ 2) → l.sum = cnt 1 l + cnt 2 l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.sum_cons, cnt_cons, cnt_cons, sum_le2 (fun y hy => h y (by simp [hy]))]
    have := h x (by simp)
    split <;> split <;> omega

/-- Counts of a decreasing list with entries `≤ 2`. -/
def cum3 (l : List Nat) : Nat × Nat × Nat := (l.length, cnt 1 l, cnt 2 l)

/-- Count dominance of decreasing lists with entries `≤ 2` gives prefix dominance. -/
theorem prefix_of_cum3 {l l' : List Nat} (hs : l.Pairwise (· ≥ ·)) (hs' : l'.Pairwise (· ≥ ·))
    (h2 : ∀ x ∈ l, x ≤ 2) (hu : l.length ≤ l'.length) (hv : cnt 1 l ≤ cnt 1 l') (hw : cnt 2 l ≤ cnt 2 l') :
    ∀ i (hi : i < l.length), l[i] ≤ l'[i]'(by omega) := by
  intro i hi
  have hx := h2 _ (List.getElem_mem hi)
  have hi' : i < l'.length := by omega
  rcases (by omega : l[i] = 0 ∨ l[i] = 1 ∨ l[i] = 2) with h | h | h
  · omega
  · have := (ge_iff_cnt hs 1 i hi).mp (by omega)
    have := (ge_iff_cnt hs' 1 i hi').mpr (by omega)
    omega
  · have := (ge_iff_cnt hs 2 i hi).mp (by omega)
    have := (ge_iff_cnt hs' 2 i hi').mpr (by omega)
    omega
