module

public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Field

/-! # Type constraints from the visible fields of allocated records -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype
open Core Elaboration

theorem Group.field_spec {H : Header} {G : Group H} {k : Key} {f : G.FieldId}
    (h : G.field? k = some f) :
    (G.body f.index).record? = some f.record ∧ H.modulePath ++ [f.record.label f.slot] = k :=
  Group.Proofs.field_spec h

namespace Adapter

/-- A resolved selector with no missing numeric arguments. Its slot is
in the declared record even when the source uses a module alias. -/
structure FieldSignature (P : Prepared) (ns : Namespace) (p : Surface.Path) where
  active : Active P P.types
  id : active.group.FieldId
  labels : (active.group.body id.index).record? = some id.record
  visible : fieldKey ns p = some (active.header.modulePath ++ [id.record.label id.slot])
  plain : (active.law.head id.index).numArity = 0

variable {P : Prepared} {ns : Namespace} {p : Surface.Path}

def Prepared.fieldSignature? (P : Prepared) (ns : Namespace) (p : Surface.Path) :
    Option (FieldSignature P ns p) :=
  match key : fieldKey ns p with
  | none => none
  | some k => P.lookupGroup rfl fun g =>
    match found : g.group.field? k with
    | none => none
    | some id =>
      if plain : (g.law.head id.index).numArity = 0 then
        let ok := Group.field_spec found
        some ⟨g, id, ok.1, key.trans (congrArg some ok.2.symm), plain⟩
      else none

namespace FieldSignature
variable (f : FieldSignature P ns p)

abbrev head := f.active.law.head f.id.index

def scheme : Scheme :=
  ⟨f.head.arity, .arr (f.active.law.self f.id.index anchor)
    (f.active.law.fields f.id.index anchor f.id.record.tag f.id.slot)⟩

variable {n : Nat} (σ : Fin f.head.arity → Ty n)

def record : Record P P.types n :=
  ⟨f.active.focus f.id.index f.id.record.tag anchor σ, f.active.valid,
    f.id.record.label, f.id.record.single, f.labels⟩

theorem specializes :
    f.scheme.body.subst σ = .arr (f.record σ).branch.self ((f.record σ).branch.arg f.id.slot) ∧
    fieldKey ns p = some ((f.record σ).key f.id.slot) :=
  ⟨rfl, f.visible⟩

end FieldSignature

/-- Use one fresh instantiation of the arrow per field. Unify its
domain with the record and its codomain with the supplied value. -/
def Prepared.fieldScheme? (P : Prepared) (ns : Namespace) (p : Surface.Path) : Option Scheme :=
  (P.fieldSignature? ns p).map FieldSignature.scheme

end Adapter
end Silmaril.Logic.Lem.Datatype
