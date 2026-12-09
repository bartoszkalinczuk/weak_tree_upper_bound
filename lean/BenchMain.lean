import TreeCert
import TreeCert.Parse
def bench (path : String) : IO Unit := do
  let input ← IO.FS.readBinFile path
  let t0 ← IO.monoMsNow
  match parse input with
  | .error e => IO.println e
  | .ok (u, c) =>
    let t1 ← IO.monoMsNow
    IO.println s!"parse {t1 - t0} ms, n = {u.n}"; (← IO.getStdout).flush
    let T := u.typeTable
    let mut D : Array Bits := #[]
    for b in [0:u.n] do
      D := D.push (u.row T D b)
      if b % 1000 == 0 then
        IO.println s!"  row {b}: {(← IO.monoMsNow) - t1} ms"; (← IO.getStdout).flush
    IO.println s!"D rows {D.size}, total limbs {D.foldl (· + ·.size) 0}"
    let t2 ← IO.monoMsNow
    IO.println s!"buildD {t2 - t1} ms"
    let U := Cert.ups u
    IO.println s!"ups {U.foldl (· + ·.size) 0}"
    let t3 ← IO.monoMsNow
    IO.println s!"ups {t3 - t2} ms"
    IO.println s!"check {Cert.check u c}"
    let t4 ← IO.monoMsNow
    IO.println s!"check {t4 - t3} ms"

def main (args : List String) : IO Unit := bench args.head!
