import TreeCert
/-! Exploration driver (not part of the proof): runs `skelCheck` with generated boxes. -/
open Tree

def kindStr : FKind → String
  | .ray => "ray" | .tri => "tri" | .quad => "quad" | .tok k => s!"tok {k}"

def main (args : List String) : IO Unit := do
  if args.headD "" == "rest" then
    for i in [0, 1, 3, 9, 10, 11, 12, 13, 15, 17, 19, 20] do
      let o := openings97.getD i []
      let bx := if args.length > 1 then pruneBoxes (genBoxes o 6 7) else genBoxes o 6 7
      let fams := bx.map Box.fspec
      let grow := (fams.filter fun f => match f.kind with | .tri => true | .quad => true | _ => false).length
      let rays := (fams.filter fun f => match f.kind with | .ray => true | _ => false).length
      let toks := fams.length - grow - rays
      let pk := bx.findIdx fun b => b.shape == .leaf && b.fr == [0]
      let est := (7 + toks) * 2 ^ rays
      let cov := deadAt o 7 && skelCovered o 6 7 bx && bx.all (Box.wf 6)
      if grow ≥ 2 || est > 10000000 then
        IO.println s!"#{i}: boxes {bx.length} (tok {toks}, ray {rays}, tri/quad {grow}), cov {cov}: skipped"
      else
        let v := phi2 (initSt2 fams pk) true 7
        IO.println s!"#{i}: boxes {bx.length} (tok {toks}, ray {rays}, tri/quad {grow}), cov {cov}, pathCheck {pathCheck o 6 7 bx pk}, paths-last {v}"
    return
  if args.headD "" == "path" then
    for i in [28, 30] do
      let o := openings97.getD i []
      let bx := genBoxes o 6 7
      let v := phi2 (initSt2 (bx.map Box.fspec) 0) true 7
      IO.println s!"#{i}: pathCheck {pathCheck o 6 7 bx 0}, paths-last potential {v}"
    return
  if args.headD "" == "pp" then
    for i in [9, 10, 28, 30] do
      let o := openings97.getD i []
      let bx := pruneBoxes (genBoxes o 6 7)
      IO.println s!"#{i}: pathCheck {pathCheck o 6 7 bx 0}, pot {phi2 (initSt2 (bx.map Box.fspec) 0) true 7}"
    return
  if args.headD "" == "dump2" then
    for i in [0, 1, 3, 11, 12, 13, 15, 17, 19, 20] do
      IO.println s!"#{i}"
      for b in pruneBoxes (genBoxes (openings97.getD i []) 6 7) do
        IO.println s!"  {repr b.shape} base {b.base} free {b.fr} -> {kindStr b.fspec.kind} off {b.fspec.off}"
    return
  if args.headD "" == "v19" then
    let bx := pruneBoxes (genBoxes (openings97.getD 19 []) 6 7)
    let fams := bx.map Box.fspec
    IO.println s!"generic {(initSt fams).phi 7}, paths-last {phi2 (initSt2 fams 0) true 7}, bound {restBound}"
    return
  if args.headD "" == "dump" then
    for i in [9, 10, 19] do
      IO.println s!"#{i}"
      for b in genBoxes (openings97.getD i []) 6 7 do
        IO.println s!"  {repr b.shape} base {b.base} free {b.fr} -> {kindStr b.fspec.kind} off {b.fspec.off}"
    return
  let C := (args.headD "6").toNat!
  let L := 7
  for i in [2, 4, 5, 6, 7, 16, 18, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 28, 30] do
    let o := openings97.getD i []
    let boxes := genBoxes o C L
    let fams := boxes.map Box.fspec
    let grow := (fams.filter fun f => match f.kind with | .tri => true | .quad => true | _ => false).length
    let rays := (fams.filter fun f => match f.kind with | .ray => true | _ => false).length
    let toks := fams.length - grow - rays
    let est := (7 + toks) * 2 ^ rays
    let wf := boxes.all (Box.wf C)
    let cov := deadAt o L && skelCovered o C L boxes
    if grow ≥ 2 || est > 10000000 then
      IO.println s!"#{i}: boxes {boxes.length} (tok {toks}, ray {rays}, tri/quad {grow}) wf {wf} cov {cov}: potential skipped"
    else
      let phi := (initSt fams).phi 7
      IO.println s!"#{i}: boxes {boxes.length} (tok {toks}, ray {rays}, tri/quad {grow}) wf {wf} cov {cov}: potential {phi} {if phi ≤ restBound then "OK" else "TOO BIG"}"
