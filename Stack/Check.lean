import Stack.Compiler

namespace Stack

/-- Execute on heights alone. Failure means an instruction lacks operands. -/
def check : Code → Nat → Option Nat
  | [], h => some h
  | .push _ :: k, h | .load _ :: k, h => check k (h + 1)
  | .apply _ :: k, h + 2 => check k (h + 1)
  | .apply _ :: _, _ => none

/-- Exact for arbitrary bytecode, including programs outside the compiler image. -/
theorem check_exact (ρ : Env) (p : Code) (s : Values) :
    check p s.length = (run ρ p s).map List.length := by
  induction p generalizing s with
  | nil => rfl
  | cons i k ih =>
    cases i with
    | push n => exact ih (n :: s)
    | load x => exact ih (ρ x :: s)
    | apply op =>
      match s with
      | [] | [_] => rfl
      | b :: a :: t => exact ih (op.apply a b :: t)

theorem underflow_iff (ρ : Env) (p : Code) (s : Values) :
    check p s.length = none ↔ run ρ p s = none := by
  rw [check_exact ρ]
  cases run ρ p s <;> simp

theorem check_compile (e : Expr) (h : Nat) :
    check (compile e) h = some (h + 1) := by
  have proof := check_exact (fun _ => 0) (compile e) (List.replicate h 0)
  simpa [compile_correct] using proof

end Stack
