import Stack
open Stack

def main : IO Unit := do
  let e := Expr.bin .sub (.var "x") (.bin .mul (.lit 3) (.lit 4))
  let env : Env := fun name => if name == "x" then 20 else 0
  let p := compile (fold e)
  IO.println "x - (3 * 4), x = 20"
  IO.println s!"Instructions: {(compile e).length} -> {p.length}"
  IO.println s!"Final height: {repr (check p 0)}"
  IO.println s!"Result stack: {repr (run env p [])}"
  IO.println s!"With an extra subtraction: {repr (check (p ++ [.apply .sub]) 0)}"
