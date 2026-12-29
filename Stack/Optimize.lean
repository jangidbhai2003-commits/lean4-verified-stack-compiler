import Stack.Compiler

namespace Stack

/-- Reduce only closed literal pairs. Variables remain runtime inputs. -/
def combine (op : Op) : Expr → Expr → Expr
  | .lit a, .lit b => .lit (op.apply a b)
  | l, r => .bin op l r

def fold : Expr → Expr
  | .bin op l r => combine op (fold l) (fold r)
  | e => e

theorem eval_combine (ρ : Env) (op : Op) (l r : Expr) :
    eval ρ (combine op l r) = op.apply (eval ρ l) (eval ρ r) := by
  cases l <;> cases r <;> rfl

theorem eval_fold (ρ : Env) (e : Expr) : eval ρ (fold e) = eval ρ e := by
  induction e <;> simp [fold, eval_combine, eval, *]

theorem optimized_correct (ρ : Env) (e : Expr) (s : Values) :
    run ρ (compile (fold e)) s = some (eval ρ e :: s) := by
  rw [compile_correct, eval_fold]

def cost : Expr → Nat
  | .bin _ l r => cost l + cost r + 1
  | _ => 1

theorem emit_length (e : Expr) (k : Code) :
    (emit e k).length = cost e + k.length := by
  induction e generalizing k with
  | lit | var => simp [emit, cost, Nat.add_comm]
  | bin op l r ihl ihr =>
    simp only [emit, ihl, ihr, List.length_cons, cost]
    omega

theorem combine_cost (op : Op) (l r : Expr) :
    cost (combine op l r) ≤ cost l + cost r + 1 := by
  cases l <;> cases r <;> simp [combine, cost]

theorem fold_cost (e : Expr) : cost (fold e) ≤ cost e := by
  induction e with
  | lit | var => exact Nat.le_refl _
  | bin op l r ihl ihr =>
    exact Nat.le_trans (combine_cost op (fold l) (fold r))
      (Nat.add_le_add (Nat.add_le_add ihl ihr) (Nat.le_refl 1))

theorem never_longer (e : Expr) :
    (compile (fold e)).length ≤ (compile e).length := by
  simpa [compile, emit_length] using fold_cost e

end Stack
