import BRC

open BRC

def showCheck (label : String) (C D : Declaration) : IO Unit := do
  IO.println label
  match certify.{0} C D with
  | .valid _ => IO.println "  valid"
  | .invalid edges _ =>
    let pairs := edges.map fun (x,y) => (x.val + 1, y.val + 1)
    IO.println s!"  invalid, counterexample (one-based pairs): {repr pairs}"

def main : IO Unit := do
  showCheck "SYM and TRA imply REF"
    ⟨false,true,true,false,false,false,false,false,false⟩
    ⟨true,false,false,false,false,false,false,false,false⟩
  showCheck "ACC and NTR imply ANT" accNtr antOnly
  let c : Declaration := { accNtr with ntr := false, asm := true, irf := true }
  IO.println s!"Minimum for ACC ASM IRF: {repr (properties.filter (minimum c).has)}"
