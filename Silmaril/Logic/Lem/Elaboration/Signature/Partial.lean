module

public import Silmaril.Logic.Lem.Elaboration.Signature.Defs
public import Silmaril.Logic.Lem.Inference.Defs

/-! # Recovering anonymous ordinary type arguments on formal parameters -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

/-- These indexed names cannot occur in source type annotations. -/
def inferredNames (n : Nat) : List String := (List.range n).map fun i => "#" ++ toString i

/-- Every parameter is distinct and recoverable from the exported type. -/
abbrev Signature.UsesParams (sig : Signature) : Prop :=
  sig.params.Nodup ∧
    ∀ i : Fin sig.scheme.arity, i.val ∈ (Inference.instantiate (n := 0) sig.scheme 0).vars

namespace PartialDomain

mutual

/-- Replace each hole by a fresh ordinary parameter, in written order.
Reject source variables so the private parameter list cannot capture one.
Recurse on type nodes so that even a declined proposal reduces in the
kernel without computing the size of a source variable. -/
def numberNode : Surface.TypeNode → StateT Nat Option Surface.TypeNode
  | .wild => fun i => some (.var ("#" ++ toString i), i + 1)
  | .app p ts => do return .app p (← numbers ts)
  | .paren ⟨s, t⟩ => do return .paren ⟨s, ← numberNode t⟩
  | .arrow ⟨s, t⟩ ⟨r, u⟩ => do return .arrow ⟨s, ← numberNode t⟩ ⟨r, ← numberNode u⟩
  | .tuple ts => do return .tuple (← numbers ts)
  | .length x => pure (.length x)
  | .var _ | .backend .. => fun _ => none

def numbers : List Surface.Ty → StateT Nat Option (List Surface.Ty)
  | [] => pure []
  | ⟨s, t⟩ :: ts => do return ⟨s, ← numberNode t⟩ :: (← numbers ts)

end

def number (t : Surface.Ty) : StateT Nat Option Surface.Ty := do
  return ⟨t.span, ← numberNode t.val⟩

def hasHoles (t : Surface.Ty) : Bool := (number t 0).any (·.2 != 0)

/-- Lookup and alias specialization use the declaration's original namespace.
An alias that erases an anonymous argument leaves its type undetermined. -/
def Forms (ns : Namespace) (t : Surface.Ty) (sig : Signature) : Prop :=
  sig.UsesParams ∧ ∃ u k, number t 0 = some (u, k) ∧ k ≠ 0 ∧
    sig.params = inferredNames k ∧ TypeIn ns sig.params u.val sig.result

def read (ns : Namespace) (fuel : Nat) (t : Surface.Ty) : Option {sig // Forms ns t sig} :=
  match h : number t 0 with
  | none => none
  | some (u, k) =>
    if nz : k ≠ 0 then do
      let ⟨a, ha⟩ ← (lowerTypeIn ns (inferredNames k) fuel u).toOption
      let sig : Signature := ⟨inferredNames k, a⟩
      if ok : sig.UsesParams then return ⟨sig, ok, u, k, h, nz, rfl, ha⟩ else none
    else none

/-- Demand an instance of the entire template and unambiguous source grouping. -/
def Fits (ns : Namespace) (t : Surface.Ty) {n} (a : Core.Ty n) : Prop :=
  TupleShape.clear a ∧ ∃ sig, Forms ns t sig ∧ ∃ σ, sig.result.subst σ = a

def check (ns : Namespace) (fuel : Nat) (t : Surface.Ty) {n} (a : Core.Ty n) :
    Option (PLift (Fits ns t a)) := do
  if clear : TupleShape.clear a then
    let ⟨sig, formed⟩ ← read ns fuel t
    let ⟨σ, eq⟩ ← (arguments sig.scheme a t.span).toOption
    return ⟨clear, sig, formed, σ, eq⟩
  else none

end PartialDomain
end Silmaril.Logic.Lem.Elaboration
