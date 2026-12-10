module

public import Silmaril.Logic.Lem.Datatype.Defs
public import Silmaril.Logic.Lem.Datatype.Template.Thms

/-! # Checked classification of positive recursive fields -/

public section

namespace Silmaril.Logic.Lem.Datatype
open Core

namespace Field
variable (H : Header)

/-- Classification preserves the whole field type at every numeric specialization. -/
abbrev Classified (t : Template H.params H.lengths) :=
  {s : Field H // ∀ ν, s.type ν = t.erase ν}

private def direct (i : H.Index) (ns : Fin H.lengths → NumExpr H.lengths)
    (ts : Fin H.params → Template H.params H.lengths) :
    Option (Classified H (.named (H.head i) ns ts)) :=
  if hn : ∀ j, ns j = .var j then
    if ht : ∀ j, (ts j).param? = some j then
      some ⟨.member i, fun ν => by
        have h := fun j => Template.param?_eq (ht j)
        simp only [type, Numeric.Ty.erase, Ty.specialize, hn, h, NumExpr.eval, Header.self]⟩
    else none
  else none

private def named (c : TypeCtor) (ns : Fin c.numArity → NumExpr H.lengths)
    (ts : Fin c.arity → Template H.params H.lengths) (i : H.Index) :
    Option (Classified H (.named c ns ts)) :=
  if h : c = H.head i then by subst c; exact direct H i ns ts else none

/-- Recursion cannot hide under an arrow or an unknown external functor. -/
def classify (t : Template H.params H.lengths) : Option (Classified H t) :=
  if h : t.Uses H.old then some ⟨.atom ⟨t, h⟩, fun _ => rfl⟩
  else
    match t with
    | .list a => do
      let x ← classify a
      return ⟨.list x.val, fun ν => congrArg Ty.list (x.property ν)⟩
    | .prod a b => do
      let x ← classify a
      let y ← classify b
      return ⟨.prod x.val y.val, fun ν => by
        simp only [type, Numeric.Ty.erase, x.property ν, y.property ν]⟩
    | .named c ns ts => (List.finRange H.names.length).findSome? (named H c ns ts)
    | _ => none

end Field
end Silmaril.Logic.Lem.Datatype
