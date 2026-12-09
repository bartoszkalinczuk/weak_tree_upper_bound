import TreeCert
import TreeCert.Parse

/-!
`certcheck` reads a certificate in the format of `proofs/cert/certcheck.c` from stdin:

  n start nlim cap
  n lines: size k c_1 .. c_k
  W                       (64-bit words per set)
  W hex words: the starting set
  levels: m, then m sets of W hex words

and runs the verified `Cert.check` (soundness: `Cert.sound`). The parser is not verified; it only
produces the data that the theorem is about.
-/

def mainCheck (args : List String) : IO UInt32 := do
  let input ← match args with
    | [path] => IO.FS.readBinFile path
    | _ => do (← IO.getStdin).readBinToEnd
  match parse input with
  | .error e => IO.println s!"FAIL parse {e}"; return 1
  | .ok (u, c) =>
    if Cert.check u c then
      IO.println s!"OK {c.levels.size - 1} ({u.n} trees, {c.levels.foldl (· + ·.size) 0} sets)"
      return 0
    else
      IO.println "FAIL check"; return 1

def main (args : List String) : IO UInt32 := mainCheck args
