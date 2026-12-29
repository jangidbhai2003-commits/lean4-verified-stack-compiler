# Lean Stack

A verified compiler for integer expressions in Lean 4. A small stack machine runs the generated code, and a separate checker predicts underflow without knowing any input values.

Consider `x - (3 * 4)`. At compile time the value of `x` is unknown, but the product can already be evaluated.

| Stage | Instructions in execution order |
| --- | --- |
| Direct compilation | `load x` → `push 3` → `push 4` → `mul` → `sub` |
| After folding | `load x` → `push 12` → `sub` |

With `x = 20` and an initial stack of `[42]`, the optimized program leaves `[8, 42]`. Starting on an empty stack also works. Append one more subtraction, though, and the initial height matters. The checker rejects that longer program at height zero and accepts it at height one.

## Run locally

With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The project pins Lean 4.19.0 and uses only the bundled standard library.

```sh
lake build
lake exe demo
lake env lean Tests.lean
lake env lean Audit.lean
```

Expected demo output

```text
x - (3 * 4), x = 20
Instructions: 5 -> 3
Final height: some 1
Result stack: some [8]
With an extra subtraction: none
```

## Proofs

Start with [the machine](Stack/Machine.lean). The stack top is the list head, so subtraction pops the right operand first. A missing operand is the only runtime error.

| Theorem | Guarantee |
| --- | --- |
| [compile_correct](Stack/Compiler.lean) | For every environment and initial stack, execution pushes the source value and preserves the stack underneath. |
| [optimized_correct](Stack/Optimize.lean) | Constant folding followed by compilation satisfies the same specification. |
| [never_longer](Stack/Optimize.lean) | Folding never increases the emitted instruction count. |
| [check_exact](Stack/Check.lean) | For any bytecode, checking the initial height gives exactly the optional length of the runtime result. |
| [underflow_iff](Stack/Check.lean) | The checker rejects precisely when execution fails. |
| [check_compile](Stack/Check.lean) | Compiled expressions increase any starting height by one. |

### Why generalize over the rest of the program?

An induction hypothesis about running a complete expression on an empty stack gets stuck at a binary operation. The left child runs with the right child and the operator still pending. The right child runs with the left value already on the stack.

The key lemma in [Compiler.lean](Stack/Compiler.lean) quantifies over both the remaining code `k` and stack `s`.

```lean
run ρ (emit e k) s = run ρ k (eval ρ e :: s)
```

Applying it twice handles the two children. Instantiating it with an empty suffix yields compiler correctness. Emitting into a suffix also avoids concatenating intermediate instruction lists.

### Where the guarantees end

The environment maps every variable to an integer. Arithmetic uses unbounded integers. Division, branches, and missing-variable errors are outside this machine model. Adding a value-dependent failure such as division by zero would invalidate the exact height-only failure prediction. The size bound counts instructions, so it makes no claim about the cost of large integer literals.

[Tests.lean](Tests.lean) covers concrete boundary cases. [Audit.lean](Audit.lean) prints dependencies for the six public guarantees. The GitHub workflow runs both on pushes and pull requests.
