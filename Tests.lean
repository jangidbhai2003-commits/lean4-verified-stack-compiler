import Stack
open Stack

private def env : Env := fun x => if x == "x" then 20 else -1
private def sample := Expr.bin .sub (.var "x") (.bin .mul (.lit 3) (.lit 4))

-- Operand order matters. Addition-only examples would miss a reversed pop.
example : run env [.push 2, .push 7, .apply .sub] [] = some [-5] := by decide
example : run env (compile sample) [42] = some [8, 42] := by decide
example : compile (fold sample) = [.load "x", .push 12, .apply .sub] := by decide
example : fold (.bin .add (.lit 5) (.bin .mul (.lit 2) (.lit 3))) = .lit 11 := by decide
example : fold (.bin .add (.var "x") (.lit 0)) = .bin .add (.var "x") (.lit 0) := by decide
example : run env [] [3, 1] = some [3, 1] := by decide
example : check [.apply .mul] 0 = none := by decide
example : check [.apply .mul] 1 = none := by decide
example : check [.apply .mul] 2 = some 1 := by decide
example : check [.push 1, .push 2, .apply .add, .apply .sub] 0 = none := by decide
example : run env [.load "y", .apply .add] [] = none := by decide
example : run env [.load "y", .apply .add] [4] = some [3] := by decide
