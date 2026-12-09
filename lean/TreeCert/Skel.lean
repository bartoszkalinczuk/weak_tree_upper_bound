import TreeCert.Perm

/-!
# Skeletons of binary trees

A tree in which every vertex has at most two children is `build s ks`: a skeleton `s` (every vertex
with 0 or 2 children) and, for each skeleton vertex in preorder, the number of unary vertices above
it. Lengthening chains gives an embedding (`emb_build`).
-/

open Tree

inductive Shape where
  | leaf
  | bin (l r : Shape)
deriving DecidableEq, Repr

namespace Shape

def nv : Shape → Nat
  | leaf => 1
  | bin l r => 1 + l.nv + r.nv

theorem nv_pos (s : Shape) : 1 ≤ s.nv := by cases s <;> simp [nv] <;> omega

def cmp : Shape → Shape → Ordering
  | leaf, leaf => .eq
  | leaf, bin _ _ => .lt
  | bin _ _, leaf => .gt
  | bin a b, bin c d => match cmp a c with
    | .eq => cmp b d
    | o => o

theorem cmp_swap : ∀ a b : Shape, cmp b a = (cmp a b).swap
  | leaf, leaf => rfl
  | leaf, bin _ _ => rfl
  | bin _ _, leaf => rfl
  | bin a b, bin c d => by
    simp only [cmp]
    rw [cmp_swap a c]
    cases h : cmp a c <;> simp [Ordering.swap, cmp_swap b d]

theorem cmp_eq : ∀ {a b : Shape}, cmp a b = .eq → a = b
  | leaf, leaf, _ => rfl
  | leaf, bin _ _, h => by simp [cmp] at h
  | bin _ _, leaf, h => by simp [cmp] at h
  | bin a b, bin c d, h => by
    simp only [cmp] at h
    cases h1 : cmp a c <;> rw [h1] at h <;> simp at h
    rw [cmp_eq h1, cmp_eq h]

end Shape

def chainU : Nat → Tree → Tree
  | 0, x => x
  | k + 1, x => node [chainU k x]

def build : Shape → List Nat → Tree
  | .leaf, ks => chainU (ks.headD 0) (node [])
  | .bin l r, ks => chainU (ks.headD 0) (node [build l (ks.tail.take l.nv), build r (ks.tail.drop l.nv)])

theorem size_chainU : ∀ k x, (chainU k x).size = k + x.size
  | 0, x => by simp [chainU]
  | k + 1, x => by rw [chainU, Tree.size_node]; simp [size_chainU k x]; omega

theorem sum_take_drop (ks : List Nat) (n : Nat) : (ks.take n).sum + (ks.drop n).sum = ks.sum := by
  rw [← List.sum_append, List.take_append_drop]

theorem size_build : ∀ (s : Shape) (ks : List Nat), ks.length = s.nv → (build s ks).size = s.nv + ks.sum
  | .leaf, [], h => by simp [Shape.nv] at h
  | .leaf, [k], _ => by simp [build, size_chainU, Shape.nv, Tree.size_node]; omega
  | .leaf, _ :: _ :: _, h => by simp [Shape.nv] at h
  | .bin _ _, [], h => by simp only [Shape.nv, List.length_nil] at h; omega
  | .bin l r, k :: ks, h => by
    simp only [Shape.nv, List.length_cons] at h
    simp only [build, List.headD_cons, List.tail_cons, size_chainU, Tree.size_node, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Shape.nv]
    rw [size_build l _ (by simp; omega), size_build r _ (by simp; omega)]
    have := sum_take_drop ks l.nv
    omega

theorem emb_chainU_mono {x y : Tree} (h : Emb x y) : ∀ {k k' : Nat}, k ≤ k' → Emb (chainU k x) (chainU k' y)
  | 0, 0, _ => h
  | 0, k' + 1, _ => Emb.child (List.mem_singleton.mpr rfl) (emb_chainU_mono h (Nat.zero_le k'))
  | k + 1, 0, hk => absurd hk (by omega)
  | k + 1, k' + 1, hk => emb_node1 (emb_chainU_mono h (by omega))

/-- Pointwise order of chain vectors. -/
def PLe (ks ks' : List Nat) : Prop := ks.length = ks'.length ∧ ∀ i, ks.getD i 0 ≤ ks'.getD i 0

theorem PLe.take {ks ks' : List Nat} (h : PLe ks ks') (n : Nat) : PLe (ks.take n) (ks'.take n) := by
  refine ⟨by simp only [List.length_take, h.1], fun i => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split
  · have := h.2 i; simpa only [List.getD_eq_getElem?_getD] using this
  · simp

theorem PLe.drop {ks ks' : List Nat} (h : PLe ks ks') (n : Nat) : PLe (ks.drop n) (ks'.drop n) := by
  refine ⟨by simp only [List.length_drop, h.1], fun i => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have := h.2 (n + i); simpa only [List.getD_eq_getElem?_getD] using this

theorem PLe.tail {ks ks' : List Nat} (h : PLe ks ks') : PLe ks.tail ks'.tail := by
  have := h.drop 1; simpa using this

theorem PLe.head {ks ks' : List Nat} (h : PLe ks ks') : ks.headD 0 ≤ ks'.headD 0 := by
  have := h.2 0
  cases ks <;> cases ks' <;> simp_all

/-- Lengthening chains gives an embedding. -/
theorem emb_build : ∀ (s : Shape) {ks ks' : List Nat}, PLe ks ks' → Emb (build s ks) (build s ks')
  | .leaf, _, _, h => emb_chainU_mono (Emb.refl _) h.head
  | .bin l r, _, _, h =>
    emb_chainU_mono (emb_node2 (emb_build l (h.tail.take _)) (emb_build r (h.tail.drop _))) h.head

/-! ## Canonical decomposition -/

def capV (C : Nat) (ks : List Nat) : List Nat := ks.map fun k => min k C

/-- Canonical shapes: left subtree not smaller than the right one. -/
def canonS : Shape → Bool
  | .leaf => true
  | .bin l r => decide (Shape.cmp l r ≠ .lt) && canonS l && canonS r

/-- Canonical chain vectors: for equal subtrees, leaves ordered by their chains, other subtrees by
their capped chain vectors (lexicographically). -/
def canonB (C : Nat) : Shape → List Nat → Bool
  | .leaf, _ => true
  | .bin l r, ks =>
    canonB C l (ks.tail.take l.nv) && canonB C r (ks.tail.drop l.nv) &&
      (l != r || (if l = .leaf then decide ((ks.tail.drop l.nv).headD 0 ≤ (ks.tail.take l.nv).headD 0)
        else decide (capV C (ks.tail.drop l.nv) ≤ capV C (ks.tail.take l.nv))))

theorem Equiv.trans {a b c : Tree} (h1 : Equiv a b) (h2 : Equiv b c) : Equiv a c :=
  ⟨Emb.trans h1.1 h2.1, Emb.trans h2.2.1 h1.2.1, h1.2.2.trans h2.2.2⟩

theorem Equiv.symm {a b : Tree} (h : Equiv a b) : Equiv b a := ⟨h.2.1, h.1, h.2.2.symm⟩

theorem equiv_node2 {a1 a2 b1 b2 : Tree} (h1 : Equiv a1 b1) (h2 : Equiv a2 b2) :
    Equiv (node [a1, a2]) (node [b1, b2]) :=
  ⟨emb_node2 h1.1 h2.1, emb_node2 h1.2.1 h2.2.1, by
    rw [Tree.size_node, Tree.size_node]; simp [h1.2.2, h2.2.2]⟩

theorem build_bin (l r : Shape) (k : Nat) (ks1 ks2 : List Nat) (h : ks1.length = l.nv) :
    build (.bin l r) (k :: (ks1 ++ ks2)) = chainU k (node [build l ks1, build r ks2]) := by
  simp only [build, List.headD_cons, List.tail_cons]
  rw [← h, List.take_left, List.drop_left]

theorem build_succ (s : Shape) (k : Nat) (ks : List Nat) :
    build s ((k + 1) :: ks) = node [build s (k :: ks)] := by
  cases s <;> simp [build, chainU]

theorem canonB_head (C : Nat) (s : Shape) (k k' : Nat) (ks : List Nat) :
    canonB C s (k :: ks) = canonB C s (k' :: ks) := by
  cases s <;> rfl

theorem canonB_bin (C : Nat) (l r : Shape) (k : Nat) (ks1 ks2 : List Nat) (h : ks1.length = l.nv) :
    canonB C (.bin l r) (k :: (ks1 ++ ks2)) =
      (canonB C l ks1 && canonB C r ks2 &&
        (l != r || (if l = .leaf then decide (ks2.headD 0 ≤ ks1.headD 0)
          else decide (capV C ks2 ≤ capV C ks1)))) := by
  simp only [canonB, List.tail_cons, List.take_left' h, List.drop_left' h]

def T1s : Tree := node [node [], node [], node []]

/-- Every tree avoiding `(()()())` is equivalent to a canonical `build s ks`. -/
theorem decomp (C : Nat) : ∀ t : Tree, ¬ Emb T1s t →
    ∃ s ks, canonS s = true ∧ ks.length = s.nv ∧ canonB C s ks = true ∧ Equiv t (build s ks)
  | node [], _ => ⟨.leaf, [0], rfl, rfl, rfl, Emb.refl _, Emb.refl _, rfl⟩
  | node [c], h => by
    have hc : ¬ Emb T1s c := fun e => h (Emb.child (List.mem_singleton.mpr rfl) e)
    obtain ⟨s, ks, h1, h2, h3, he⟩ := decomp C c hc
    obtain ⟨k, rest, rfl⟩ : ∃ k rest, ks = k :: rest := by
      cases ks with
      | nil => have := Shape.nv_pos s; simp at h2; omega
      | cons k rest => exact ⟨k, rest, rfl⟩
    refine ⟨s, (k + 1) :: rest, h1, by simpa using h2, by rw [canonB_head C s (k + 1) k]; exact h3, ?_⟩
    rw [build_succ]
    exact ⟨emb_node1 he.1, emb_node1 he.2.1, by rw [Tree.size_node, Tree.size_node]; simp [he.2.2]⟩
  | node [c1, c2], h => by
    have h1 : ¬ Emb T1s c1 := fun e => h (Emb.child (by simp) e)
    have h2 : ¬ Emb T1s c2 := fun e => h (Emb.child (by simp) e)
    obtain ⟨s1, ks1, a1, b1, d1, e1⟩ := decomp C c1 h1
    obtain ⟨s2, ks2, a2, b2, d2, e2⟩ := decomp C c2 h2
    -- keep the order, or swap the children
    have keep : ∀ {sa sb : Shape} {ka kb : List Nat} {ta tb : Tree}, canonS sa = true → canonS sb = true →
        ka.length = sa.nv → kb.length = sb.nv → canonB C sa ka = true → canonB C sb kb = true →
        Equiv ta (build sa ka) → Equiv tb (build sb kb) → Shape.cmp sa sb ≠ .lt →
        (sa = sb → (if sa = .leaf then kb.headD 0 ≤ ka.headD 0 else capV C kb ≤ capV C ka)) →
        Equiv (node [ta, tb]) (build (.bin sa sb) (0 :: (ka ++ kb))) ∧
          canonS (.bin sa sb) = true ∧ (0 :: (ka ++ kb)).length = (Shape.bin sa sb).nv ∧
          canonB C (.bin sa sb) (0 :: (ka ++ kb)) = true := by
      intro sa sb ka kb ta tb ca cb la lb na nb ea eb hcmp hord
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [build_bin _ _ _ _ _ la]; exact equiv_node2 ea eb
      · simp [canonS, ca, cb, hcmp]
      · simp [Shape.nv, la, lb]; omega
      · rw [canonB_bin _ _ _ _ _ _ la]
        simp only [na, nb, Bool.true_and, Bool.or_eq_true, bne_iff_ne, ne_eq]
        by_cases hs : sa = sb
        · right; have := hord hs; split <;> simp_all
        · left; exact hs
    rcases hc : Shape.cmp s1 s2 with _ | _ | _
    · -- s1 < s2: swap
      have hc' : Shape.cmp s2 s1 = .gt := by rw [Shape.cmp_swap, hc]; rfl
      obtain ⟨e, x⟩ := keep a2 a1 b2 b1 d2 d1 e2 e1 (by rw [hc']; simp) (fun hs => by
        subst hs; rw [hc'] at hc; simp at hc)
      exact ⟨_, _, x.1, x.2.1, x.2.2, (equiv_of_perm (List.Perm.swap c2 c1 [])).trans e⟩
    · -- equal shapes: order by the chains
      have hs := Shape.cmp_eq hc
      subst hs
      by_cases hl : s1 = .leaf
      · by_cases ho : ks2.headD 0 ≤ ks1.headD 0
        · obtain ⟨e, x⟩ := keep a1 a2 b1 b2 d1 d2 e1 e2 (by rw [hc]; simp) (fun _ => by rw [ite_eq_left hl]; exact ho)
          exact ⟨_, _, x.1, x.2.1, x.2.2, e⟩
        · obtain ⟨e, x⟩ := keep a2 a1 b2 b1 d2 d1 e2 e1 (by rw [hc]; simp) (fun _ => by rw [ite_eq_left hl]; omega)
          exact ⟨_, _, x.1, x.2.1, x.2.2, (equiv_of_perm (List.Perm.swap c2 c1 [])).trans e⟩
      · by_cases ho : capV C ks2 ≤ capV C ks1
        · obtain ⟨e, x⟩ := keep a1 a2 b1 b2 d1 d2 e1 e2 (by rw [hc]; simp) (fun _ => by rw [ite_eq_right hl]; exact ho)
          exact ⟨_, _, x.1, x.2.1, x.2.2, e⟩
        · have ho' : capV C ks1 ≤ capV C ks2 := (List.le_total _ _).resolve_right ho
          obtain ⟨e, x⟩ := keep a2 a1 b2 b1 d2 d1 e2 e1 (by rw [hc]; simp) (fun _ => by rw [ite_eq_right hl]; exact ho')
          exact ⟨_, _, x.1, x.2.1, x.2.2, (equiv_of_perm (List.Perm.swap c2 c1 [])).trans e⟩
    · obtain ⟨e, x⟩ := keep a1 a2 b1 b2 d1 d2 e1 e2 (by rw [hc]; simp) (fun hs => by
        subst hs; have := Shape.cmp_swap s1 s1; rw [hc] at this; simp [Ordering.swap] at this)
      exact ⟨_, _, x.1, x.2.1, x.2.2, e⟩
  | node (c1 :: c2 :: c3 :: rest), h => absurd (T1_le (cs := c1 :: c2 :: c3 :: rest) (by simp)) h

/-! ## Finitely many skeletons -/

def Shape.nl : Shape → Nat
  | .leaf => 1
  | .bin l r => l.nl + r.nl

theorem Shape.nl_pos (s : Shape) : 1 ≤ s.nl := by
  induction s with
  | leaf => simp [Shape.nl]
  | bin l r ihl ihr => simp [Shape.nl]; omega

def zeros (s : Shape) : List Nat := List.replicate s.nv 0

theorem build_zero_bin (l r : Shape) :
    build (.bin l r) (zeros (.bin l r)) = node [build l (zeros l), build r (zeros r)] := by
  have : zeros (.bin l r) = 0 :: (zeros l ++ zeros r) := by
    simp only [zeros, Shape.nv, List.replicate_append_replicate]
    rw [show 1 + l.nv + r.nv = (l.nv + r.nv) + 1 by omega, List.replicate_succ]
  rw [this, build_bin _ _ _ _ _ (by simp [zeros])]; rfl

/-- Pruning leaves: a skeleton with at least `m` leaves contains one with exactly `m` leaves. -/
theorem prune : ∀ (s : Shape) (m : Nat), 1 ≤ m → m ≤ s.nl →
    ∃ s', s'.nl = m ∧ Emb (build s' (zeros s')) (build s (zeros s))
  | .leaf, m, h1, h2 => ⟨.leaf, by simp [Shape.nl] at h2 ⊢; omega, Emb.refl _⟩
  | .bin l r, m, h1, h2 => by
    simp only [Shape.nl] at h2
    have hl := Shape.nl_pos l
    have hr := Shape.nl_pos r
    rw [build_zero_bin]
    by_cases hm : m = 1
    · exact ⟨.leaf, by simp [Shape.nl, hm], Emb.leaf_emb _⟩
    · -- split m = a + b with 1 ≤ a ≤ nl l, 1 ≤ b ≤ nl r
      obtain ⟨la, ha, ea⟩ := prune l (min (m - 1) l.nl) (by omega) (by omega)
      obtain ⟨rb, hb, eb⟩ := prune r (m - min (m - 1) l.nl) (by omega) (by omega)
      refine ⟨.bin la rb, by simp [Shape.nl, ha, hb]; omega, ?_⟩
      rw [build_zero_bin]
      exact emb_node2 ea eb

/-- All shapes with `n` leaves (every child order). -/
def shapesAll : Nat → List Shape
  | 0 => []
  | n + 1 => if n = 0 then [.leaf] else
      (List.range n).attach.flatMap fun ⟨m, hm⟩ =>
        have : m + 1 < n + 1 := by have := List.mem_range.mp hm; omega
        have : n - m < n + 1 := by omega
        (shapesAll (m + 1)).flatMap fun a => (shapesAll (n - m)).map fun b => .bin a b
termination_by n => n

theorem mem_shapesAll : ∀ s : Shape, s ∈ shapesAll s.nl
  | .leaf => by simp [Shape.nl, shapesAll]
  | .bin l r => by
    have hl := Shape.nl_pos l
    have hr := Shape.nl_pos r
    obtain ⟨n, hn⟩ : ∃ n, l.nl + r.nl = n + 1 := ⟨l.nl + r.nl - 1, by omega⟩
    simp only [Shape.nl, hn]
    rw [shapesAll, ite_eq_right (by omega)]
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨⟨l.nl - 1, List.mem_range.mpr (by omega)⟩, List.mem_attach _ _, l, ?_, r, ?_, rfl⟩
    · rw [show l.nl - 1 + 1 = l.nl by omega]; exact mem_shapesAll l
    · rw [show n - (l.nl - 1) = r.nl by omega]; exact mem_shapesAll r
