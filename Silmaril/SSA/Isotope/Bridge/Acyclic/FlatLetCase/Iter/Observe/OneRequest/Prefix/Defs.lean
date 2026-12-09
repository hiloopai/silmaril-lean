module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Defs

/-! # One-request blocks after an operation-free prefix

`prefixOneRequest f` holds when the flat code is a sequence of operation-free
bindings (`let₁` or `let₂`), followed by a one-request block
(`oneRequestBlock`: `let₁ (op g x) k` with operation-free `x` and `k`).
A decoded or unpacked parameter is such a prefix. The check is boolean, on
the written syntax.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

universe u

variable {Φ : Type u}

/-- **A one-request block after operation-free bindings.** -/
def prefixOneRequest {labels : Nat} : {n : Nat} → Flat Φ labels n → Bool
  | _, .let₁ a k => oneRequestBlock (.let₁ a k) || (FlatLetCase.opFree a && prefixOneRequest k)
  | _, .let₂ a k => FlatLetCase.opFree a && prefixOneRequest k
  | _, _ => false

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
