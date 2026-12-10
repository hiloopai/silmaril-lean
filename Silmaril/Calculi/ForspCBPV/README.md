# Lambda calculus and recursive CBPV in Forsp

[Thms.lean](Thms.lean) proves that the compilers preserve successful
weak evaluations and infinite evaluations. The target is the shared
[Forsp machine](../Forsp/Thms.lean). Each compiler produces a finite
`Forsp.Obj` program. In particular, the code for a fixed point contains
one copy of its body and uses ordinary self-application at run time.

## Source languages

[Lambda.lean](Lambda.lean) gives independent environment semantics for
untyped lambda terms with variables, literals, abstractions and applications.
Both strategies stop at an unapplied lambda.

- `CBV.Eval` evaluates the operator and then the operand. A function
  captures its definition context. `CBV.translate` returns thunked functions
  and uses two binds before applying a forced function.
- `CBN.Eval` suspends the operand in the caller's context and evaluates it
  on each lookup. `CBN.translate` thunks operands and forces variables.
  There is no memoization.

[Source.lean](Source.lean) separates CBPV values from computations.
A terminal is either a returned value or a lambda with a captured
environment. The fixed point `fix x m` evaluates `m` with `x` bound to
a suspension of the fixed point in its original environment.
`force_self_iff` states this unfolding law even when the suspension is
forced in a different scope.

[Divergence.lean](Divergence.lean) defines an infinite evaluation as a
path through required subevaluations. For example, entering the body of a
bind requires a finite evaluation of its first computation to a return.
Entering that first computation needs no such premise. The source rules
are independent of the target machine and use no fuel. For each source,
`Eval.deterministic` proves uniqueness of the terminal result and
`Eval.not_diverges` rules out an infinite chain after a successful evaluation.

## Translation and observations

[Defs.lean](Defs.lean) builds code in front of a supplied suffix. In the
table, capital letters stand for recursively translated terms. Parentheses
create lexical closures. Each function terminal occupies one stack slot,
including a partially applied function.

| Source form | Generated Forsp |
| --- | --- |
| variable, literal, thunk | `^x`, literal, `(M)` |
| return, force | `V`, `V force` |
| bind | `(M $x N) force` |
| lambda, application | `($x M)`, `V M force` |
| fixed point | `($x M) ($f ($x (^x x) f) ($x (^x x) f) force) force` |
| binary operation | `L R op` |

Source binder names in the table are schematic. User keys begin with
`#u`. The CBV temporaries are `#f` and `#a`. The internal names of Y
are literal `f` and `x`. The bind wrapper confines rebinding to the call.
`compile_forceDef` and `Code.y_reference` identify the generated force
installation and Y body with the shared reference programs.

| Public result | Guarantee |
| --- | --- |
| `y_unfold`, `self_unfold` | Y enters an arbitrary functional closure with a delayed self-call. Forcing that thunk re-enters the same functional and renews the thunk. Saved frames restore the caller upon return. |
| `value_sound`, `comp_sound` | In matching environments a positive prefix leaves exactly one related object above the original stack and resumes the supplied code suffix with the original bindings and frames. |
| `compile_sound`, `compile_literal` | A closed evaluation reaches `done` after installing force. Literal results agree exactly. Closure bodies and their captures are related by `Represents` and `Encodes`. |
| `comp_diverges`, `compile_diverges` | An infinite source evaluation yields a single infinite path of shared `Forsp.Step` transitions. |
| `CBV` and `CBN` | Each namespace provides `translate_sound`, `translate_diverges`, `compile_sound` and `compile_diverges`. |
| `Returns.run`, `run_diverges` | The reference evaluator reaches the same terminal result for every sufficiently large budget, or remains live for every budget in the divergent case. |

## Primitive contract and limits

`Model` accepts arbitrary data, primitive indices, allocation and world
types. It fixes string symbols and the reserved word `quote`. The base
environment supplies `push` and `pop`. Each successful source binary
operation must resolve to a primitive under a name distinct from `quote`,
`force` and the `#` namespace. Its required reply consumes two data
objects, right operand on top, and returns one data object. It preserves
the remaining stack, environment and world. The final world of a
successful translation is reachable by allocations alone.

For a relational primitive specification the theorem supplies a witnessing
run. Additional primitive replies may give other outcomes.
[Reference.lean](Reference.lean) instantiates the contract with the
shared deterministic handler and wrapping `Int64` subtraction and
multiplication. Allocation preserves input and output. Identity tests on
closures, stack or environment inspection and I/O are outside the source
fragment.

The general executable theorem starts at `Forsp.Config.start` with the
compiled object. It bypasses the reader's pair-labelling pass. The proof
does not verify parsing, the C implementation or resource bounds.
The results are forward simulations. They do not assert type safety,
reflection of stuck terms or contextual equivalence. For instance, the
source has no rule for forcing a literal, while Forsp can push passive
data when forced.

## Checking the examples

From the project root with its pinned Lean toolchain, run

```sh
lake build --wfail +Silmaril.Calculi.ForspCBPV.Examples
lake env leanchecker --fresh Silmaril.Calculi.ForspCBPV.Examples
```

[Programs.lean](Programs.lean) and [Examples.lean](Examples.lean) include
Church selection, lexical shadowing and the term `(λunused. 7) Ω`. The
last returns 7 by name and diverges by value. A direct fixed-point loop
also remains live at every budget.

`falling_returns` proves the falling factorial for every natural count
and starting word. A Scott numeral selects the zero or successor thunk
and supplies the predecessor. The recursive branch calls itself on that
predecessor and the decremented word. `factorial_returns` specializes
the starting word to the count. This example uses the article's Y with
higher-order branch selection. The shared [factorial program](../Forsp/Examples.lean)
uses `eq` and `cswap`. Executable checks include 5! = 120 both with
direct execution and through `Forsp.Reference.run` with pair labelling.

## References

- Anthony Bonkoski, [Forsp](https://xorvoid.com/forsp.html), especially the
  sections on lambda calculus, CBPV and recursion and the definition of force.
- [Reference evaluator](https://github.com/xorvoid/forsp/blob/0c2a5c3eb5029b262b2696f89cc5f5bd9a8910e3/forsp.c)
  and [Forsp programs](https://github.com/xorvoid/forsp/blob/0c2a5c3eb5029b262b2696f89cc5f5bd9a8910e3/examples/forsp.fp)
  at the revision cited by the article.
- Paul Blain Levy, [Call-by-Push-Value](https://www.cs.bham.ac.uk/~pbl/papers/thesisqmwphd.pdf),
  PhD thesis, 2001. This development covers a weak, untyped fragment.
