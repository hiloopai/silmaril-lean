module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Equations
public import Silmaril.Logic.Lem.Pattern.Primitives.Defs
public import Silmaril.Logic.Lem.Recursion.Targets.Native.Defs

/-! # A single unfolding for a curried match on natural numbers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch
open Core Indreln.Binders Pattern
variable {F : Fragment} {k : Kind} {d : Nat} {Γ : Ctx 1 d}

/-- Inverse of the argument permutation in `Kind.pinTerm`. -/
def Kind.unpinTerm : (k : Kind) → Term F Γ (.arr (.arr .nat k.rest) k.type)
  | .repeat => .lam (.var 0)
  | .generate => .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1))))
  | .square => .lam (.lam (.lam (.lam (.lam
      (.app (.app (.app (.app (.var 4) (.var 0)) (.var 3)) (.var 2)) (.var 1))))))

/-- Select an original arm with the recursive oracle and the matched
number in scope. Only the offset arm binds the remainder. -/
def Arms.dispatch (e : Arms F k) (data : Hom Data.fragment F) : List (Fin k.offset) →
    Term (F.sum Primitives.fragment) ((one k.type).push .nat) k.type
  | [] =>
    let step : Term F Fin.elim0 (.arr .nat (.arr k.type k.type)) := .lam (.lam e.step)
    let j := Term.app ((Primitives.subtract k.offset).map Hom.right) (.var 0)
    .app (.app (rename (fun i => i.elim0) (step.map Hom.left)) j) (.var 1)
  | i :: rest =>
    let test := Term.app ((Primitives.natEq i.val).map Hom.right) (.var 0)
    let base := rename (Directives.Inline.shift (one k.type) .nat) ((e.base i).map Hom.left)
    .app (.app (.app ((Data.cond k.type).map (data.comp Hom.left)) test) base) (e.dispatch data rest)

/-- Extend the preceding signature by the existing pattern operations.
There is no global for the recursive function in the operator. -/
def Arms.operator (e : Arms F k) (data : Hom Data.fragment F) :
    Term (F.sum Primitives.fragment) Fin.elim0 (.arr k.type k.type) :=
  let body := e.dispatch data (List.finRange k.offset)
  .lam (.app k.unpinTerm (.lam (.app (.app k.pinTerm (.var 0)) body)))

/-- The checked rows of the declaration determine a symbol of the
specified scheme in the final frame. The carrier equality transports
the runtime back to the type model at the declaration. -/
def NativeAt (w : Elaboration.World) (s : Elaboration.Scope) (b : Source.Binding)
    (k : Kind) (v : Elaboration.Frame) : Prop :=
  letI := w.types
  ∃ (o : Origin w s b) (eq : o.kind = k) (q : Program w.frag k)
    (h : v.types = w.types) (c : v.frag.Const ⟨1, k.type⟩),
    let e : Arms w.frag k := eq ▸ o.arms
    q.Validates w.runtime e ∧ v.lookup (s.key (Source.name b)) = some ⟨_, c⟩ ∧
    ∀ δ, v.runtimeAt h _ c δ = q.value w.runtime δ ∧
      Native.Determines (e.operator w.data) (w.runtime.sum Pattern.Primitives.model) δ (v.runtimeAt h _ c δ)

end Silmaril.Logic.Lem.Recursion.NatMatch
