import Std

namespace Stack

inductive Op where
  | add | sub | mul
  deriving Repr, DecidableEq

def Op.apply : Op → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

abbrev Env := String → Int
abbrev Values := List Int

inductive Expr where
  | lit (n : Int)
  | var (name : String)
  | bin (op : Op) (lhs rhs : Expr)
  deriving Repr, DecidableEq

def eval (ρ : Env) : Expr → Int
  | .lit n => n
  | .var x => ρ x
  | .bin op l r => op.apply (eval ρ l) (eval ρ r)

inductive Instr where
  | push (n : Int)
  | load (name : String)
  | apply (op : Op)
  deriving Repr, DecidableEq

abbrev Code := List Instr

/-- The stack top is the list head. The right operand arrives last. -/
def run (ρ : Env) : Code → Values → Option Values
  | [], s => some s
  | .push n :: k, s => run ρ k (n :: s)
  | .load x :: k, s => run ρ k (ρ x :: s)
  | .apply op :: k, b :: a :: s => run ρ k (op.apply a b :: s)
  | .apply _ :: _, _ => none

end Stack
