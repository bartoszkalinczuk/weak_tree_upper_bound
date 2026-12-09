import TreeCert.Univ
import Std.Data.HashMap

/-!
# Certificate check and its soundness

A certificate lists, for each level `k = 0..L`, alive sets (bitsets over the universe). The check:
the universe is valid; the starting set `mask` lies inside a level-0 set; and for every set `A` of
level `k` and every tree `t ∈ A` with at most `start + k + 1 + nlim` vertices, `A \ up(t)` lies
inside a set of level `k + 1` (there is no level `L + 1`, so no move may be legal at level `L`).

`sound`: then every bad sequence of universe trees from `mask` with `|T_i| ≤ start + i + 1 + nlim`
(0-based `i`) has at most `L` trees.
-/

structure Cert where
  start : Nat
  nlim : Nat
  cap : Nat
  mask : Bits
  levels : Array (Array Bits)

namespace Cert

def lev (c : Cert) (k : Nat) : Array Bits := c.levels.getD k #[]

def limit (c : Cert) (k : Nat) : Nat := c.start + k + 1 + c.nlim

/-- Unverified search for a covering set (hash lookup, then a scan); the answer is checked. -/
def findCover (next : Array Bits) (idx : Std.HashMap (Array Nat) Nat) (B : Bits) : Option Nat :=
  match idx.get? B with
  | some j => some j
  | none => next.findIdx? fun C => Bits.subset B C

def covers (next : Array Bits) (idx : Std.HashMap (Array Nat) Nat) (B : Bits) : Bool :=
  match findCover next idx B with
  | some j => Bits.subset B (next.getD j #[]) && decide (j < next.size)
  | none => false

theorem covers_spec {next : Array Bits} {idx : Std.HashMap (Array Nat) Nat} {B : Bits}
    (h : covers next idx B = true) : ∃ j, j < next.size ∧ ∀ b, B.mem b = true → (next.getD j #[]).mem b = true := by
  unfold covers at h
  split at h
  · rename_i j _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨j, h.2, fun b hb => Bits.subset_spec h.1 hb⟩
  · cases h

def mkIndex (next : Array Bits) : Std.HashMap (Array Nat) Nat :=
  (List.range next.size).foldl (fun m j => m.insert (next.getD j #[]) j) {}

def checkLevel (u : Univ) (ups : Array Bits) (c : Cert) (k : Nat) : Bool :=
  let cur := c.lev k
  let next := c.lev (k + 1)
  let idx := mkIndex next
  Bits.allBelow cur.size fun i =>
    let A := cur.getD i #[]
    Bits.allBelow u.n fun t =>
      !(A.mem t && decide (u.sizeOf t ≤ c.limit k)) || covers next idx (A.diff (ups.getD t #[]))

def ups (u : Univ) : Array Bits :=
  let T := u.typeTable
  let D := u.buildD T u.n
  Array.ofFn fun (t : Fin u.n) => u.up D t

def check (u : Univ) (c : Cert) : Bool :=
  u.valid &&
  decide (0 < c.levels.size) &&
  decide (c.start + (c.levels.size - 1) + c.nlim + 1 ≤ c.cap) &&
  Bits.subset c.mask (Bits.ofPred u.words fun t => decide (t < u.n)) &&
  covers (c.lev 0) (mkIndex (c.lev 0)) c.mask &&
  (let U := ups u
   Bits.allBelow c.levels.size fun k => checkLevel u U c k)

theorem ups_get {u : Univ} {t : Nat} (h : t < u.n) :
    (ups u).getD t #[] = u.up (u.buildD u.typeTable u.n) t := by
  have h' : t < (ups u).size := by simpa [ups] using h
  rw [Array.getD_of_lt' _ _ h']
  simp [ups]

/-- Sequences: `seq[i]` is the tree played at (0-based) step `i`. -/
def Alive (u : Univ) (c : Cert) (seq : List Nat) (k b : Nat) : Prop :=
  c.mask.mem b = true ∧ ∀ i (hi : i < seq.length), i < k → ¬ Emb (u.tree seq[i]) (u.tree b)

theorem sound (u : Univ) (c : Cert) (h : check u c = true) (seq : List Nat)
    (hmask : ∀ t ∈ seq, c.mask.mem t = true)
    (hsize : ∀ i (hi : i < seq.length), u.sizeOf seq[i] ≤ c.limit i)
    (hbad : ∀ i j (hi : i < j) (hj : j < seq.length), ¬ Emb (u.tree seq[i]) (u.tree seq[j])) :
    seq.length ≤ c.levels.size - 1 := by
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hv, hpos⟩, _⟩, hmaskn⟩, h0⟩, hlev⟩ := h
  have hlev := Bits.allBelow_spec hlev
  -- invariant: some level-k set contains every alive tree
  have inv : ∀ k, k ≤ seq.length → k < c.levels.size →
      ∃ j, j < (c.lev k).size ∧ ∀ b, Alive u c seq k b → ((c.lev k).getD j #[]).mem b = true := by
    intro k
    induction k with
    | zero =>
      intro _ _
      obtain ⟨j, hj, hc⟩ := covers_spec h0
      exact ⟨j, hj, fun b hb => hc b hb.1⟩
    | succ k ih =>
      intro hk hkL
      obtain ⟨j, hj, hC⟩ := ih (by omega) (by omega)
      have hks : k < seq.length := by omega
      let t := seq[k]
      have ht : Alive u c seq k t := by
        refine ⟨hmask t (by simp [t]), fun i hi hik => hbad i k hik hks⟩
      have htC := hC t ht
      have htn : t < u.n := by
        have := Bits.subset_spec hmaskn ht.1
        rw [Bits.mem_ofPred] at this
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.2
      have hl := Bits.allBelow_spec (hlev k (by omega)) j hj
      have hm := Bits.allBelow_spec hl t htn
      have hsz : u.sizeOf t ≤ c.limit k := hsize k hks
      simp only [htC, hsz, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at hm
      obtain ⟨j', hj', hcov⟩ := covers_spec hm
      refine ⟨j', hj', fun b hb => hcov b ?_⟩
      rw [Bits.mem_diff, ups_get htn]
      have hbk : Alive u c seq k b := ⟨hb.1, fun i hi hik => hb.2 i hi (by omega)⟩
      simp only [hC b hbk, Bool.true_and, Bool.not_eq_true']
      cases e : (u.up (u.buildD u.typeTable u.n) t).mem b
      · rfl
      · exact absurd (Univ.up_sound _ hv e) (hb.2 k hks (by omega))
  -- a move at level L would need a level L + 1
  by_cases hlen : seq.length ≤ c.levels.size - 1
  · exact hlen
  · exfalso
    let L := c.levels.size - 1
    obtain ⟨j, hj, hC⟩ := inv L (by omega) (by omega)
    have hLs : L < seq.length := by omega
    let t := seq[L]
    have ht : Alive u c seq L t := ⟨hmask t (by simp [t]), fun i hi hik => hbad i L hik hLs⟩
    have htn : t < u.n := by
      have := Bits.subset_spec hmaskn ht.1
      rw [Bits.mem_ofPred] at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
    have hl := Bits.allBelow_spec (hlev L (by omega)) j hj
    have hm := Bits.allBelow_spec hl t htn
    have hsz : u.sizeOf t ≤ c.limit L := hsize L hLs
    simp only [hC t ht, hsz, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at hm
    obtain ⟨j', hj', _⟩ := covers_spec hm
    have hout : ¬ (L + 1 < c.levels.size) := by omega
    have : (c.lev (L + 1)).size = 0 := by simp [lev, Array.getD, hout]
    omega

end Cert
