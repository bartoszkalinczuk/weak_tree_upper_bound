import TreeCert.Tree
import TreeCert.Bits

/-!
# A universe of trees given by child-index lists, and a sound embedding table

Tree `i` of the universe has the trees `kids[i]` as children (all with smaller indices). The table
`D[b]` claims a set of `a` with `a ≤ b`; `buildD_sound` proves every claim. Claims come from two
rules only: `a` embeds into a child of `b` (read off earlier rows), or a root matching found by an
unverified search and then checked (`checkMatch`).
-/

theorem Array.getD_of_lt' {α : Type} (s : Array α) {j : Nat} (d : α) (h : j < s.size) :
    s.getD j d = s[j] := by
  simp [Array.getD, h]

structure Univ where
  size : Array Nat
  kids : Array (Array Nat)

namespace Univ

def n (u : Univ) : Nat := u.size.size

def kidsOf (u : Univ) (i : Nat) : Array Nat := u.kids.getD i #[]

def sizeOf (u : Univ) (i : Nat) : Nat := u.size.getD i 0

/-- The checked shape conditions: one child list per tree, children have smaller indices, and the
stored sizes are 1 + the sum of the children's sizes. -/
def valid (u : Univ) : Bool :=
  u.kids.size == u.size.size &&
  Bits.allBelow u.n fun i =>
    (u.kidsOf i).all (· < i) &&
    u.sizeOf i == 1 + (u.kidsOf i).foldl (fun s c => s + u.sizeOf c) 0

def tree (u : Univ) (i : Nat) : Tree :=
  Tree.node ((u.kidsOf i).toList.map fun c => if h : c < i then u.tree c else Tree.leaf)
termination_by i

theorem kids_lt {u : Univ} (hv : u.valid = true) (i : Nat) : ∀ c ∈ (u.kidsOf i).toList, c < i := by
  intro c hc
  unfold valid at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  by_cases hi : i < u.n
  · have := (Bits.allBelow_spec hv.2 i hi)
    simp only [Bool.and_eq_true] at this
    have h1 := this.1
    rw [Array.all_eq_true'] at h1
    simpa using h1 c (by simpa using hc)
  · have : u.kidsOf i = #[] := by
      simp [kidsOf, Array.getD, n] at hi ⊢
      omega
    simp [this] at hc

theorem tree_children {u : Univ} (hv : u.valid = true) (i : Nat) :
    (u.tree i).children = (u.kidsOf i).toList.map u.tree := by
  rw [tree]
  simp only [Tree.children]
  apply List.map_congr_left
  intro c hc
  simp [kids_lt hv i c hc]

/-! ## Root matchings -/

/-- Duplicate-free check with a Boolean array of the values seen so far (updated in place). -/
def noDupB : List Nat → Array Bool → Bool
  | [], _ => true
  | x :: xs, seen => decide (x < seen.size) && !seen.getD x false && noDupB xs (seen.setIfInBounds x true)

theorem getD_setIfInBounds_true (seen : Array Bool) (x y : Nat) (hx : x < seen.size) :
    (seen.setIfInBounds x true).getD y false = (y == x || seen.getD y false) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases e : x = y
  · subst e; simp [hx]
  · simp [e, Ne.symm e]

theorem noDupB_spec : ∀ (l : List Nat) (seen : Array Bool), noDupB l seen = true →
    l.Nodup ∧ ∀ x ∈ l, seen.getD x false = false
  | [], _, _ => ⟨List.Pairwise.nil, by simp⟩
  | x :: xs, seen, h => by
    simp only [noDupB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨hlt, hx⟩, hrest⟩ := h
    obtain ⟨hnd, hfresh⟩ := noDupB_spec xs _ hrest
    refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
    · intro hm
      have := hfresh x hm
      rw [getD_setIfInBounds_true seen x x hlt] at this
      simp at this
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · have := hfresh y hy
        rw [getD_setIfInBounds_true seen x y hlt] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.2

/-- Duplicate-free check with a bitset (a `Nat`) of the values seen so far. -/
def noDupGo : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, seen => !seen.testBit x && noDupGo xs (seen ||| 2 ^ x)

theorem noDupGo_spec : ∀ (l : List Nat) (seen : Nat), noDupGo l seen = true →
    l.Nodup ∧ ∀ x ∈ l, seen.testBit x = false
  | [], _, _ => ⟨List.Pairwise.nil, by simp⟩
  | x :: xs, seen, h => by
    simp only [noDupGo, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hx, hrest⟩ := h
    obtain ⟨hnd, hfresh⟩ := noDupGo_spec xs _ hrest
    refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
    · intro hm
      have := hfresh x hm
      simp [Nat.testBit_or, Nat.testBit_two_pow] at this
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · have := hfresh y hy
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

/-- `f` assigns to the `i`-th child of `a` the `f[i]`-th child of `b`; checked: right length, in
range, injective, and each child of `a` is claimed (by an earlier row) to embed into its image. -/
def checkMatch (u : Univ) (D : Array Bits) (a b : Nat) (f : Array Nat) : Bool :=
  let ka := u.kidsOf a
  let kb := u.kidsOf b
  f.size == ka.size &&
  (Bits.allBelow f.size fun i =>
    decide (f.getD i 0 < kb.size) &&
    (D.getD (kb.getD (f.getD i 0) 0) #[]).mem (ka.getD i 0)) &&
  noDupB f.toList (Array.replicate kb.size false)

/-- The rows used by `checkMatch` are sound for the children of `b`. -/
def RowsSound (u : Univ) (D : Array Bits) (b : Nat) : Prop :=
  ∀ c ∈ (u.kidsOf b).toList, ∀ a, (D.getD c #[]).mem a = true → Emb (u.tree a) (u.tree c)

theorem checkMatch_sound {u : Univ} (hv : u.valid = true) {D : Array Bits} {a b : Nat}
    {f : Array Nat} (hc : u.checkMatch D a b f = true) (hD : u.RowsSound D b) :
    Emb (u.tree a) (u.tree b) := by
  unfold checkMatch at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hsz, hall⟩, hnd⟩ := hc
  have hall := Bits.allBelow_spec hall
  have hnd := (noDupB_spec _ _ hnd).1
  -- unfold the two trees as nodes over the child lists
  have ea : u.tree a = Tree.node ((u.kidsOf a).toList.map u.tree) := by
    rw [← tree_children hv a]; cases h : u.tree a; rfl
  have eb : u.tree b = Tree.node ((u.kidsOf b).toList.map u.tree) := by
    rw [← tree_children hv b]; cases h : u.tree b; rfl
  rw [ea, eb]
  have hlen : ∀ i : Fin ((u.kidsOf a).toList.map u.tree).length, i.val < f.size := by
    intro i; have := i.isLt; simp at this; omega
  refine Emb.root (fun i => ⟨f.getD i 0, ?_⟩) ?_ ?_
  · have := hall i (hlen i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    simpa using this.1
  · intro i j hij
    simp only [Fin.mk.injEq] at hij
    apply Fin.ext
    have hi := hlen i
    have hj := hlen j
    rw [Array.getD_of_lt' f 0 hi, Array.getD_of_lt' f 0 hj] at hij
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · have hne := List.Pairwise.rel_getElem_of_lt (l := f.toList) (i := i.val) (j := j.val)
        (by simpa using hi) (by simpa using hj) hnd h
      exact absurd (by simpa using hij) hne
    · exact h
    · have hne := List.Pairwise.rel_getElem_of_lt (l := f.toList) (i := j.val) (j := i.val)
        (by simpa using hj) (by simpa using hi) hnd h
      exact absurd (by simpa using hij.symm) hne
  · intro i
    have := hall i (hlen i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨hlt, hmem⟩ := this
    have hi : i.val < (u.kidsOf a).size := by have := i.isLt; simpa using this
    simp only [List.get_eq_getElem, List.getElem_map, Array.getElem_toList]
    have hca := Array.getD_of_lt' (u.kidsOf a) 0 hi
    have hcb := Array.getD_of_lt' (u.kidsOf b) 0 hlt
    rw [hca, hcb] at hmem
    exact hD _ (by simp) _ hmem

/-! ## The table -/

/-- Children grouped by tree index, with their positions (search data only, never trusted). -/
structure TypeInfo where
  ids : Array Nat
  pos : Array (Array Nat)
deriving Inhabited

def typesOf (k : Array Nat) : TypeInfo := Id.run do
  let mut ids : Array Nat := #[]
  let mut pos : Array (Array Nat) := #[]
  for p in [0:k.size] do
    let c := k[p]!
    match ids.findIdx? (· == c) with
    | some j => pos := pos.modify j (·.push p)
    | none => ids := ids.push c; pos := pos.push #[p]
  return ⟨ids, pos⟩

def typeTable (u : Univ) : Array TypeInfo := u.kids.map typesOf

/-- Unverified search for a root matching: greedy over child types (exact when the types form a
chain, e.g. paths), then typed augmenting paths. The answer is checked by `checkMatch`. -/
partial def findMatch (u : Univ) (T : Array TypeInfo) (D : Array Bits) (a b : Nat) :
    Option (Array Nat) := Id.run do
  let ka := u.kidsOf a
  let kb := u.kidsOf b
  if ka.size > kb.size then return none
  if ka.size == 0 then return some #[]
  let ga := T.getD a default
  let gb := T.getD b default
  let TA := ga.ids.size
  let TB := gb.ids.size
  let edge (x y : Nat) : Bool := (D.getD gb.ids[y]! #[]).mem ga.ids[x]!
  -- greedy: big a-types first, each to the smallest b-types that can take it
  let orderA := (Array.range TA).qsort fun x y => u.sizeOf ga.ids[x]! > u.sizeOf ga.ids[y]!
  let orderB := (Array.range TB).qsort fun x y => u.sizeOf gb.ids[x]! < u.sizeOf gb.ids[y]!
  let mut flow : Array Nat := Array.replicate (TA * TB) 0
  let mut used : Array Nat := Array.replicate TB 0
  let mut ok := true
  for x in orderA do
    let mut need := ga.pos[x]!.size
    for y in orderB do
      if need > 0 && edge x y then
        let free := gb.pos[y]!.size - used[y]!
        let take := min need free
        if take > 0 then
          flow := flow.modify (x * TB + y) (· + take)
          used := used.modify y (· + take)
          need := need - take
    if need > 0 then ok := false
  if !ok then
    -- typed augmenting paths from scratch
    flow := Array.replicate (TA * TB) 0
    used := Array.replicate TB 0
    let rec aug (x : Nat) (flow used : Array Nat) (seen : Array Bool) (fuel : Nat) :
        Option (Array Nat × Array Nat × Array Bool) := Id.run do
      if fuel == 0 then return none
      let mut seen := seen
      for y in [0:TB] do
        if seen[y]! || !edge x y then continue
        seen := seen.set! y true
        if used[y]! < gb.pos[y]!.size then
          return some (flow.modify (x * TB + y) (· + 1), used.modify y (· + 1), seen)
        for x2 in [0:TA] do
          if flow[x2 * TB + y]! > 0 then
            match aug x2 flow used seen (fuel - 1) with
            | some (fl, us, se) =>
              return some ((fl.modify (x2 * TB + y) (· - 1)).modify (x * TB + y) (· + 1), us, se)
            | none => pure ()
      return none
    for x in [0:TA] do
      for _ in [0:ga.pos[x]!.size] do
        match aug x flow used (Array.replicate TB false) (TA * TB + 1) with
        | some (fl, us, _) => flow := fl; used := us
        | none => return none
  -- expand the type-level flow into a position assignment
  let mut f : Array Nat := Array.replicate ka.size 0
  let mut nextB : Array Nat := Array.replicate TB 0
  for x in [0:TA] do
    let mut posA := 0
    for y in [0:TB] do
      for _ in [0:flow[x * TB + y]!] do
        f := f.set! ga.pos[x]![posA]! gb.pos[y]![nextB[y]!]!
        nextB := nextB.modify y (· + 1)
        posA := posA + 1
  return some f

def words (u : Univ) : Nat := (u.n + 31) / 32

def row (u : Univ) (T : Array TypeInfo) (D : Array Bits) (b : Nat) : Bits :=
  let base := (u.kidsOf b).foldl (fun s c => Bits.union s (D.getD c #[])) #[]
  Bits.union base <| Bits.ofPred u.words fun a =>
    !base.mem a && decide (a ≤ b) && decide (u.sizeOf a ≤ u.sizeOf b) &&
    decide ((u.kidsOf a).size ≤ (u.kidsOf b).size) &&
    (u.kidsOf a).all (fun x => base.mem x) &&  -- necessary for a root matching (filter only)
    match u.findMatch T D a b with
    | some f => u.checkMatch D a b f
    | none => false

def buildD (u : Univ) (T : Array TypeInfo) : Nat → Array Bits
  | 0 => #[]
  | k + 1 => let D := u.buildD T k; D.push (u.row T D k)

theorem buildD_size (u : Univ) (T : Array TypeInfo) (k : Nat) : (u.buildD T k).size = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [buildD, ih]

theorem buildD_get (u : Univ) (T : Array TypeInfo) {b k : Nat} (h : b < k) :
    (u.buildD T k).getD b #[] = u.row T (u.buildD T b) b := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [buildD]
    by_cases e : b = k
    · subst e
      have key : ∀ (D : Array Bits) (x : Bits), D.size = b → (D.push x).getD b #[] = x := by
        intro D x hD; subst hD; simp
      exact key _ _ (buildD_size u T b)
    · have hb : b < k := by omega
      rw [← ih hb]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, buildD_size, Nat.ne_of_lt hb]

theorem mem_fold_union (D : Array Bits) (l : List Nat) (s : Bits) (a : Nat) :
    (l.foldl (fun s c => Bits.union s (D.getD c #[])) s).mem a = true →
    s.mem a = true ∨ ∃ c ∈ l, (D.getD c #[]).mem a = true := by
  induction l generalizing s with
  | nil => intro h; exact Or.inl h
  | cons c l ih =>
    intro h
    rcases ih _ h with h1 | ⟨c', hc', h2⟩
    · rw [Bits.mem_union] at h1
      simp only [Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨c, by simp, h1⟩
    · exact Or.inr ⟨c', by simp [hc'], h2⟩

/-- Every claim of the table is a true embedding. -/
theorem buildD_sound {u : Univ} (T : Array TypeInfo) (hv : u.valid = true) :
    ∀ b k, b < k → ∀ a, ((u.buildD T k).getD b #[]).mem a = true → Emb (u.tree a) (u.tree b) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro k hbk a hmem
    rw [buildD_get u T hbk] at hmem
    have hrows : u.RowsSound (u.buildD T b) b := by
      intro c hc a' hm
      have hcb := kids_lt hv b c hc
      exact ih c hcb b hcb a' hm
    simp only [row, Bits.mem_union, Bool.or_eq_true] at hmem
    rcases hmem with hbase | hroot
    · have := mem_fold_union (u.buildD T b) (u.kidsOf b).toList #[] a (by
        rw [Array.foldl_toList]; exact hbase)
      rcases this with h0 | ⟨c, hc, hm⟩
      · simp [Bits.mem, Bits.limb, Array.getD] at h0
      · have eb : u.tree b = Tree.node ((u.kidsOf b).toList.map u.tree) := by
          rw [← tree_children hv b]; cases u.tree b; rfl
        rw [eb]
        exact Emb.child (List.mem_map_of_mem hc) (hrows c hc a hm)
    · rw [Bits.mem_ofPred] at hroot
      simp only [Bool.and_eq_true] at hroot
      have hm := hroot.2.2
      split at hm
      · exact checkMatch_sound hv hm hrows
      · cases hm

/-! ## Up-sets -/

/-- `up u D t` claims the set of `b` with `t ≤ b`. -/
def up (u : Univ) (D : Array Bits) (t : Nat) : Bits :=
  Bits.ofPred u.words fun b => decide (b < u.n) && (D.getD b #[]).mem t

theorem up_sound {u : Univ} (T : Array TypeInfo) (hv : u.valid = true) {t b : Nat}
    (h : (u.up (u.buildD T u.n) t).mem b = true) : Emb (u.tree t) (u.tree b) := by
  rw [up, Bits.mem_ofPred] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact buildD_sound T hv b u.n h.2.1 t h.2.2

end Univ
