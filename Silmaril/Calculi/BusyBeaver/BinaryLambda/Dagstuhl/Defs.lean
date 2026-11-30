module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Defs

/-!
# Streams for Tromp's Dagstuhl interpreter

John Tromp, *Binary Lambda Calculus and Combinatory Logic* (March 8, 2006),
§2.2, Definition 1 and §2.4, Theorems 1–2, pp. 4–7.
[DOI 10.4230/DagSemProc.06051.4](https://doi.org/10.4230/DagSemProc.06051.4)
-/

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Dagstuhl

open PaperExamples (dagstuhlInterpreter falseTerm trueTerm)

/-- The paper's `nil ≡ λx y.y`. -/
abbrev nil : Term := falseTerm

/-- The paper represents wire digit `0` by lambda `true` and `1` by lambda `false`. -/
def streamBit (bit : Bool) : Term := if bit then falseTerm else trueTerm

/-- The tuple `λp. p head tail` for closed `head` and `tail`. Within a body
built by hand, the inputs must already have indices relative to the new binder. -/
def tupleBody (head tail : Term) : Term := .lam (.app (.app (.var 0) head) tail)

/-- The paper's `(bits : tail)` with a closed residual term `tail`. The empty
prefix returns that term verbatim. Use `nil` for a terminated bit stream. -/
def streamPrefix : List Bool → Term → Term
  | [], tail => tail
  | bit :: bits, tail => tupleBody (streamBit bit) (streamPrefix bits tail)

/-- Apply the exact 210-bit `E` to its continuation and prefixed residual stream. -/
def interpret (continuation : Term) (bits : List Bool) (tail : Term) : Term :=
  .app (.app dagstuhlInterpreter continuation) (streamPrefix bits tail)

/-- The environment-taking closure emitted for an index. Each successor passes
its predecessor the tail `z false` of the binding list. -/
def indexClosure : Nat → Term
  | 0 => .lam (.app (.var 0) trueTerm)
  | n + 1 => .lam (.app (indexClosure n) (.app (.var 0) falseTerm))

/-- The environment-taking parser result with the administrative applications
from the four decoding cases of Tromp's Theorem 2 still in place. -/
def parserClosure : Term → Term
  | .var n => indexClosure n
  | .lam body => .lam (.lam (.app (parserClosure body) (tupleBody (.var 1) (.var 2))))
  | .app fn arg => .lam (.app (.app (parserClosure fn) (.var 0)) (.app (parserClosure arg) (.var 0)))

/-- Follow `index` tails of an environment and select its head using the
paper's `false` and `true` projections. -/
def selectBinding : Nat → Term → Term
  | 0, env => .app env trueTerm
  | n + 1, env => selectBinding n (.app env falseTerm)

/-- Replace each free index `n` at depth `depth` by a selection of binding
`n - depth` from the environment at index `depth`. -/
def withEnvironment (depth : Nat) : Term → Term
  | .var n => if n < depth then .var n else selectBinding (n - depth) (.var depth)
  | .lam body => .lam (withEnvironment (depth + 1) body)
  | .app fn arg => .app (withEnvironment depth fn) (withEnvironment depth arg)

/-- The paper's `λz.M z[]`, with index zero at the outer environment binder. -/
def abstractEnvironment (term : Term) : Term := .lam (withEnvironment 0 term)

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Dagstuhl
