import TreeCert.Op20A

/-! # Opening #20: the computed checks on the stage-A levels -/

open Tree Phase MP

def checks20 (lv : List (List Prof)) : Bool :=
  lv.length == 60 && lv.head? == some [Prof.full] && lv.getLast? == some [] &&
    (List.range 59).all (fun j => stepOK (lv.getD j []) (lv.getD (j + 1) []) (j + 7)) &&
    lv.all (fun L => L.all Prof.wf) &&
    (List.range 60).all (fun j => worstAt j (lv.getD j []) ≤ restBound)

theorem checks20_ok : checks20 levels20 = true := by native_decide
