/-!
# Bitsets as arrays of 32-bit limbs

`s.mem i` reads bit `i % 32` of limb `i / 32` (absent limbs are 0). Limbs stay below 2^32, so in
compiled code they are unboxed scalars; the specifications below are all that the proofs use.
-/

abbrev Bits := Array Nat

namespace Bits

def limb (s : Bits) (w : Nat) : Nat := s.getD w 0

def mem (s : Bits) (i : Nat) : Bool := (s.limb (i / 32)).testBit (i % 32)

theorem limb_eq (s : Bits) {w : Nat} (h : w < s.size) : s.limb w = s[w] := by
  simp [limb, Array.getD, h]

/-- `a \ b`, limb by limb. -/
def diff (a b : Bits) : Bits := Array.ofFn fun (w : Fin a.size) => a[w] ^^^ (a[w] &&& b.limb w)

theorem limb_diff (a b : Bits) (w : Nat) : (diff a b).limb w = a.limb w ^^^ (a.limb w &&& b.limb w) := by
  unfold diff
  by_cases h : w < a.size
  · simp [limb, Array.getD, h]
  · simp [limb, Array.getD, h]

theorem mem_diff (a b : Bits) (i : Nat) : (diff a b).mem i = (a.mem i && !b.mem i) := by
  unfold mem
  rw [limb_diff]
  cases ha : (a.limb (i / 32)).testBit (i % 32) <;>
    cases hb : (b.limb (i / 32)).testBit (i % 32) <;> simp [ha, hb, Nat.testBit_xor, Nat.testBit_and]

/-- Bounded universal quantifier: `allBelow n f = true` iff `f i = true` for all `i < n`. -/
def allBelow (n : Nat) (f : Nat → Bool) : Bool := go 0
where
  go (i : Nat) : Bool := if i < n then (if f i then go (i + 1) else false) else true
  termination_by n - i

theorem allBelow.go_spec {n : Nat} {f : Nat → Bool} :
    ∀ i, allBelow.go n f i = true → ∀ j, i ≤ j → j < n → f j = true := by
  intro i
  induction i using allBelow.go.induct n f with
  | case1 i hi hf ih =>
    intro h j hij hj
    rw [allBelow.go] at h
    simp only [hi, hf, ↓reduceIte] at h
    by_cases e : i = j
    · subst e; exact hf
    · exact ih h j (by omega) hj
  | case2 i hi hf =>
    intro h; rw [allBelow.go] at h; simp [hi, hf] at h
  | case3 i hi =>
    intro _ j hij hj; omega

theorem allBelow_spec {n : Nat} {f : Nat → Bool} (h : allBelow n f = true) :
    ∀ j, j < n → f j = true :=
  fun j hj => allBelow.go_spec 0 h j (Nat.zero_le _) hj

/-- `a ⊆ b`: every limb of `a` is contained in the corresponding limb of `b`. -/
def subset (a b : Bits) : Bool := allBelow a.size fun w => (a.limb w &&& b.limb w) == a.limb w

theorem limb_eq_zero (s : Bits) {w : Nat} (h : s.size ≤ w) : s.limb w = 0 := by
  simp [limb, Array.getD, Nat.not_lt.mpr h]

theorem subset_spec {a b : Bits} (h : subset a b = true) {i : Nat} (hi : a.mem i = true) :
    b.mem i = true := by
  unfold mem at *
  by_cases hw : i / 32 < a.size
  · have := allBelow_spec h (i / 32) hw
    simp only [beq_iff_eq] at this
    rw [← this, Nat.testBit_and] at hi
    simp at hi
    exact hi.2
  · rw [limb_eq_zero a (Nat.not_lt.mp hw)] at hi
    simp at hi

/-- `pack f k` has bit `j` set iff `j < k` and `f j`. -/
def pack (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => pack f k ||| (if f k then 2 ^ k else 0)

theorem testBit_pack (f : Nat → Bool) (k j : Nat) : (pack f k).testBit j = (decide (j < k) && f j) := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    simp only [pack, Nat.testBit_or, ih]
    by_cases e : j = k
    · subst e; cases f j <;> simp [Nat.testBit_two_pow]
    · have : j < k + 1 ↔ j < k := by omega
      cases hf : f k <;> simp [Nat.testBit_two_pow, Ne.symm e, this]

/-- The bitset with `W` limbs whose bit `i` (for `i < 32 W`) is `p i`. -/
def ofPred (W : Nat) (p : Nat → Bool) : Bits :=
  Array.ofFn fun (w : Fin W) => pack (fun j => p (32 * w.val + j)) 32

theorem mem_ofPred (W : Nat) (p : Nat → Bool) (i : Nat) :
    (ofPred W p).mem i = (decide (i < 32 * W) && p i) := by
  unfold mem
  by_cases h : i / 32 < W
  · have hi : i < 32 * W := by omega
    rw [limb_eq _ (by simpa [ofPred] using h)]
    simp only [ofPred]
    rw [Array.getElem_ofFn, testBit_pack]
    have : 32 * (i / 32) + i % 32 = i := by omega
    simp [Nat.mod_lt i (by decide : 32 > 0), this, hi]
  · have hi : ¬ i < 32 * W := by omega
    simp [limb, ofPred, Array.getD, h, hi]

/-- Limbwise union. -/
def union (a b : Bits) : Bits :=
  Array.ofFn fun (w : Fin (max a.size b.size)) => a.limb w ||| b.limb w

theorem mem_union (a b : Bits) (i : Nat) : (union a b).mem i = (a.mem i || b.mem i) := by
  unfold mem
  by_cases h : i / 32 < max a.size b.size
  · rw [limb_eq _ (by simpa [union] using h)]
    simp only [union]
    rw [Array.getElem_ofFn, Nat.testBit_or]
  · have ha : a.size ≤ i / 32 := by omega
    have hb : b.size ≤ i / 32 := by omega
    rw [limb_eq_zero a ha, limb_eq_zero b hb]
    simp [limb, union, Array.getD, h]

end Bits
