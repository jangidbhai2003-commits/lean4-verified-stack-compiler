import Stack.Machine

namespace Stack

/-- Emit into an existing suffix to avoid repeatedly appending lists. -/
def emit : Expr → Code → Code
  | .lit n, k => .push n :: k
  | .var x, k => .load x :: k
  | .bin op l r, k => emit l (emit r (.apply op :: k))

def compile (e : Expr) : Code := emit e []

/-- Even a suffix that fails must behave the same on both sides. -/
theorem run_emit (ρ : Env) (e : Expr) (k : Code) (s : Values) :
    run ρ (emit e k) s = run ρ k (eval ρ e :: s) := by
  induction e generalizing k s with
  | lit | var => rfl
  | bin op l r ihl ihr => rw [emit, ihl, ihr]; rfl

theorem compile_correct (ρ : Env) (e : Expr) (s : Values) :
    run ρ (compile e) s = some (eval ρ e :: s) :=
  run_emit ρ e [] s

end Stack
