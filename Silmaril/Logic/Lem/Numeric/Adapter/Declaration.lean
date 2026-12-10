module

public import Silmaril.Logic.Lem.Numeric.Adapter.Annotation
public import Silmaril.Logic.Lem.Numeric.Adapter.Batch
public import Silmaril.Logic.Lem.Numeric.Adapter.Closed

/-! # Numeric specifications and definitions in the selected source scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration

/-- A fixed signature goes through the common body checker. It remains
polymorphic in any ordinary type variables. -/
def FixedSpec (ns : Namespace) (s : Surface.Scheme) (sig : Signature) : Prop :=
  parameters s.quant = some sig.params ∧ sig.params.Nodup ∧ ClosedType ns sig.params s.body sig.result

inductive Specification (s : Scope) : Surface.DeclNode → Publication → Prop where
  | fixed {x ascii ty sig} : FixedSpec s.visible ty sig →
      Specification s (.spec x ascii ty) {pending := some (x.val, ascii, sig)}

def specification (s : Scope) (d : Surface.DeclNode) : Option (Check {p // Specification s d p}) :=
  match d with
  | .spec x ascii ty =>
    match h : parameters ty.quant with
    | some ps =>
      if sized ty.body.val then some <| do
        if ok : ps.Nodup then
          let ⟨a, ha⟩ ← fixedType s.visible ps ty.body
          let sig : Signature := ⟨ps, a⟩
          return ⟨{pending := some (x.val, ascii, sig)}, .fixed ⟨h, ok, ha⟩⟩
        else reject x.span "duplicate type parameter"
      else none
    | none => none
  | _ => none

end Silmaril.Logic.Lem.Numeric.Adapter
