import TreeCert.Op20B
import Std.Data.HashMap

/-!
# Opening #20, stage A: before plane 1's first move

Alive F3/F4/ray trees are described by profiles: F3 row `y` alive for `p < B[y]`, F4 row `r` (sorted
coordinates) for `hi < D[r]`, the ray for `x < Ex` (`INF` = all). Rows `≥ YY` share the last entry.
A generator lists profiles level by level (merged like `proofs/last_profiles.py`); a checker verifies
that every legal move of every tracked profile lands below a tracked profile of the next level, and
bounds the stage-B potential at every first plane-1 move.
-/

open Tree Phase MP

def INF : Nat := 1000000000
def YY : Nat := 72

structure Prof where
  B : List Nat
  D : List Nat
  Ex : Nat
deriving DecidableEq, Repr

namespace Prof

def bv (P : Prof) (y : Nat) : Nat := P.B.getD (min y YY - 1) INF
def dv (P : Prof) (r : Nat) : Nat := P.D.getD (min r YY - 1) INF

def full : Prof := ⟨List.replicate YY INF, List.replicate YY INF, INF⟩

/-- The move `(k, u, v)`: F3 `(3, p, y)`, F4 `(4, hi, lo)`, ray `(2, x, 0)`. -/
def play (P : Prof) (e : Pt) : Prof :=
  match e with
  | (3, p0, y0) =>
    ⟨P.B.mapIdx fun i v => if y0 ≤ i + 1 then min v p0 else v,
     P.D.mapIdx fun i v =>
       let v1 := if y0 ≤ i + 2 then min v p0 else v
       if p0 ≤ i + 1 then min v1 (y0 - 1) else v1,
     P.Ex⟩
  | (4, p0, r0) => ⟨P.B, P.D.mapIdx fun i v => if r0 ≤ i + 1 then min v p0 else v, P.Ex⟩
  | (2, x0, _) => ⟨P.B.map fun v => min v x0, P.D.map fun v => min v x0, min P.Ex x0⟩
  | _ => P

def legal (P : Prof) (lim : Nat) : List Pt :=
  ((List.range lim).flatMap fun y => (List.range lim).filterMap fun p =>
      if 1 ≤ y ∧ 1 ≤ p ∧ p < P.bv y ∧ 3 + p + y ≤ lim then some (3, p, y) else none) ++
  ((List.range lim).flatMap fun r => (List.range lim).filterMap fun p =>
      if 1 ≤ r ∧ r ≤ p ∧ p < P.dv r ∧ 5 + p + r ≤ lim then some (4, p, r) else none) ++
  ((List.range lim).filterMap fun x => if 1 ≤ x ∧ x < P.Ex ∧ 3 + x ≤ lim then some (2, x, 0) else none)

def le (P Q : Prof) : Bool :=
  P.B.length == Q.B.length && P.D.length == Q.D.length &&
    (P.B.zip Q.B).all (fun pq => pq.1 ≤ pq.2) && (P.D.zip Q.D).all (fun pq => pq.1 ≤ pq.2) && P.Ex ≤ Q.Ex

def join (P Q : Prof) : Prof := ⟨P.B.zipWith max Q.B, P.D.zipWith max Q.D, max P.Ex Q.Ex⟩

def key (P : Prof) : Nat × Nat × Nat × Bool :=
  (P.B.findIdx (· < INF), min (P.B.foldl min INF - 1) YY, P.D.findIdx (· < INF), decide (INF ≤ P.Ex))

/-- Well-formed: lengths, entries at most `INF`, rows nonincreasing. -/
def wf (P : Prof) : Bool :=
  P.B.length == YY && P.D.length == YY && P.B.all (· ≤ INF) && P.D.all (· ≤ INF) && P.Ex ≤ INF &&
    ((List.range (YY - 1)).all fun i => P.B.getD (i + 1) 0 ≤ P.B.getD i 0 && P.D.getD (i + 1) 0 ≤ P.D.getD i 0)

end Prof

/-- One level of the generator: all plays, merged when the F3 profile and the ray agree. -/
def nextLevel (L : List Prof) (lim : Nat) : List Prof :=
  let m : Std.HashMap (List Nat × Nat) Prof := L.foldl (fun acc P =>
    (P.legal lim).foldl (fun acc e =>
      let Q := P.play e
      match acc.get? (Q.B, Q.Ex) with
      | some R => acc.insert (Q.B, Q.Ex) (R.join Q)
      | none => acc.insert (Q.B, Q.Ex) Q) acc) {}
  m.toList.map (·.2)

def genLevels : Nat → List Prof → Nat → List (List Prof)
  | 0, L, _ => [L]
  | n + 1, L, lim => if L.isEmpty then [L] else L :: genLevels n (nextLevel L lim) (lim + 1)

def levels20 : List (List Prof) := genLevels 70 [Prof.full] 7

/-- Every legal play from `L` lies below some profile of `L'` (lookup by key, then checked). -/
def stepOK (L L' : List Prof) (lim : Nat) : Bool :=
  let idx : Std.HashMap (List Nat × Nat) Nat :=
    (L'.zipIdx).foldl (fun acc Pi => acc.insert (Pi.1.B, Pi.1.Ex) Pi.2) {}
  L.all fun P => (P.legal lim).all fun e =>
    let Q := P.play e
    match idx.get? (Q.B, Q.Ex) with
    | some i => decide (i < L'.length) && Q.le (L'.getD i Prof.full)
    | none => false

/-! ## Entry into stage B -/

namespace Prof

def entA (P : Prof) (y0 : Nat) : Nat := min ((List.range y0).findIdx fun i => P.bv (i + 1) < INF) (y0 - 1)
def entB (P : Prof) (y0 : Nat) : Nat := min (y0 - 2) (P.B.foldl min INF - 1)
def entF (P : Prof) (y0 : Nat) : Nat := min ((List.range y0).findIdx fun i => P.dv (i + 1) < INF) (y0 - 2)
def entR (P : Prof) (y0 : Nat) : Bool := decide (INF ≤ P.Ex) && decide (2 ≤ y0)

def capT (P : Prof) (x0 y0 y : Nat) : Nat :=
  min (P.bv y) (min (if y0 ≤ y then x0 - 1 else INF) (if x0 ≤ y then y0 - 1 else INF))

def capD (P : Prof) (x0 y0 r : Nat) : Nat := min (P.dv r) (if y0 ≤ r + 1 then x0 - 1 else INF)

def tokF3 (P : Prof) (x0 y0 : Nat) : List Pt :=
  let a := P.entA y0; let b := P.entB y0
  (List.range (YY - a)).flatMap fun i =>
    (List.range (P.capT x0 y0 (a + 1 + i) - 1 - b)).map fun j => (3, b + 1 + j, a + 1 + i)

def tokF4 (P : Prof) (x0 y0 : Nat) : List Pt :=
  let f := P.entF y0
  (List.range (YY - f)).flatMap fun i =>
    (List.range (P.capD x0 y0 (f + 1 + i) - (f + 1 + i))).map fun j => (4, f + 1 + i + j, f + 1 + i)

def tokRay (P : Prof) (x0 y0 : Nat) : List Pt :=
  if P.entR y0 then [] else cutRay 2 (min P.Ex (if y0 = 1 then x0 else INF))

def entry (P : Prof) (x0 y0 : Nat) : SB :=
  ⟨P.entA y0, P.entB y0, P.entF y0, P.entR y0, y0 - 1, true,
    tokRows 1 x0 y0 (x0 - y0) ++ P.tokF3 x0 y0 ++ P.tokF4 x0 y0 ++ P.tokRay x0 y0⟩

end Prof

/-- An upper bound of `phi` (ascending order instead of the best interleaving). -/
def SB.phiUp (s : SB) (M : Nat) : Nat :=
  (if s.paths then 2 else 1) * run (rows 1 (some s.r1) 0) (sortRun (s.chA ++ s.chB ++ s.chF ++ s.chR)
    (M + s.extra.length)) - M

/-- Worst total over level `j`'s profiles and all first plane-1 moves at limit `j + 7`. -/
def worstAt (j : Nat) (L : List Prof) : Nat :=
  maxList (L.flatMap fun P => (List.range (j + 7)).filterMap fun y0 =>
    if 1 ≤ y0 ∧ y0 ≤ j + 6 - y0 then some (j + 1 + (P.entry (j + 6 - y0) y0).phiUp (j + 8)) else none)
