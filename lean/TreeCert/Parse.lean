import TreeCert.Check

/-!
Unverified parser for the certificate text format (see `Main.lean`): reads numbers directly from the
bytes of the file (decimal for counts, hexadecimal for 64-bit set words). It only produces the data
that `Cert.sound` is about.
-/

structure Reader where
  data : ByteArray
  pos : Nat

namespace Reader

@[inline] def isSpace (b : UInt8) : Bool := b == 32 || b == 10 || b == 13 || b == 9

@[specialize] partial def skipFrom (data : ByteArray) (p : Nat) : Nat :=
  if h : p < data.size then (if isSpace data[p] then skipFrom data (p + 1) else p) else p

def atEnd (r : Reader) : Bool := skipFrom r.data r.pos ≥ r.data.size

@[inline] def digit (b : UInt8) : Nat :=
  if 48 ≤ b && b ≤ 57 then b.toNat - 48
  else if 97 ≤ b && b ≤ 102 then b.toNat - 87
  else if 65 ≤ b && b ≤ 70 then b.toNat - 55
  else 99

partial def numFrom (data : ByteArray) (base acc p : Nat) : Nat × Nat :=
  if h : p < data.size then
    let d := digit data[p]
    if d < base then numFrom data base (base * acc + d) (p + 1) else (acc, p)
  else (acc, p)

def readBase (base : Nat) (r : Reader) : Nat × Reader :=
  let (v, p) := numFrom r.data base 0 (skipFrom r.data r.pos)
  (v, ⟨r.data, p⟩)

def nat (r : Reader) : Nat × Reader := readBase 10 r
def hex (r : Reader) : Nat × Reader := readBase 16 r

end Reader

/-- `W` hexadecimal 64-bit words, as `2 W` 32-bit limbs. -/
def readBits (r : Reader) (W : Nat) : Bits × Reader := Id.run do
  let mut r := r
  let mut out : Array Nat := Array.mkEmpty (2 * W)
  for _ in [0:W] do
    let (w, r') := r.hex
    out := out.push (w % 2 ^ 32)
    out := out.push (w / 2 ^ 32)
    r := r'
  return (out, r)

def parse (data : ByteArray) : Except String (Univ × Cert) := Id.run do
  let mut r : Reader := ⟨data, 0⟩
  let (n, r1) := r.nat; let (start, r2) := r1.nat; let (nlim, r3) := r2.nat; let (cap, r4) := r3.nat
  r := r4
  let mut sizes : Array Nat := Array.mkEmpty n
  let mut kids : Array (Array Nat) := Array.mkEmpty n
  for _ in [0:n] do
    let (sz, r1) := r.nat; let (k, r2) := r1.nat
    r := r2
    let mut ks : Array Nat := Array.mkEmpty k
    for _ in [0:k] do
      let (c, r') := r.nat
      ks := ks.push c; r := r'
    sizes := sizes.push sz; kids := kids.push ks
  let (W, r1) := r.nat
  r := r1
  let (mask, r1) := readBits r W
  r := r1
  let mut levels : Array (Array Bits) := #[]
  let mut guard := data.size + 1
  while !r.atEnd && guard > 0 do
    guard := guard - 1
    let (m, r1) := r.nat
    r := r1
    let mut lev : Array Bits := Array.mkEmpty m
    for _ in [0:m] do
      let (b, r') := readBits r W
      lev := lev.push b; r := r'
    levels := levels.push lev
  return .ok (⟨sizes, kids⟩, ⟨start, nlim, cap, mask, levels⟩)
