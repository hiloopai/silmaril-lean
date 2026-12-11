module

public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Defs

/-! # Equations for indexed functions and allocated record projections -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings.Indexed
open Core Elaboration
variable {D : TypeModel} {g out : Store} {t : Surface.Target} {s : Scope} {id : Surface.Path}

abbrev Values (D : TypeModel) (sig : Numeric.Source.Signature) :=
  (ν : Width sig) → (δ : TyEnv sig.params.types.length) → @Val _ D δ (sig.scheme.body.erase ν.val)

/-- One selected symbol at each admitted width. Its entire dictionary
prefix is supplied before comparing the public value. -/
def FamilyAgrees (k : Key) (q : Numeric.Class.Qualified) (M : @Model D (Qualified.fragment g))
    (v : Values D q.plain) : Prop :=
  ∃ seen, ∀ (ν : Width q.plain) δ ds,
    let op := M _ (.family k q seen ν.val ν.property) δ
    Curried.uncurry δ (Qualified.domains q ν.val) _ (Qualified.lower_eq q ν.val ▸ op) ds = v ν δ

/-- Look up the allocated record once. Its head, label and position
cannot vary between width or type assignments. -/
structure Projection (f : Selector t s id) (P : Datatype.Adapter.Prepared) (D : TypeModel) where
  model : D = P.types
  active : Datatype.Adapter.Active P D
  field : active.group.FieldId
  found : P.lookupField model f.key = some ⟨active, field⟩
  position : field.slot.val = f.slot.val
  head : active.law.head field.index = Datatypes.head f.owner f.decl

variable {f : Selector t s id} {P : Datatype.Adapter.Prepared}

def Projection.branch (p : Projection f P D) (ν : Width f.sig) :
    Datatype.Adapter.Focus D f.sig.params.types.length :=
  p.active.focus p.field.index p.field.record.tag
    (fun i => ν.val (i.cast (congrArg TypeCtor.numArity p.head)))
    (fun i => .param (i.cast (congrArg TypeCtor.arity p.head)))

def Projection.Typed (p : Projection f P D) : Prop :=
  ∀ ν, .arr (p.branch ν).self ((p.branch ν).arg p.field.slot) = f.sig.scheme.body.erase ν.val

def Projection.value (p : Projection f P D) (h : p.Typed) : Values D f.sig := fun ν δ =>
  let v : Val δ (.arr (p.branch ν).self ((p.branch ν).arg p.field.slot)) :=
    fun x => (p.branch ν).project δ x p.field.slot
  h ν ▸ v

def Subject.Agrees {xs e kind sig pub} (u : Subject t g s id xs e kind sig pub out)
    (records : Option Datatype.Adapter.Prepared) (M : @Model D (Qualified.fragment out))
    (v : Values D sig) : Prop :=
  match u with
  | .pending (x := x) q .. => FamilyAgrees (s.key x) q M v
  | .live (k := k) q .. => FamilyAgrees k q M v
  | .field f => ∃ P, records = some P ∧ ∃ (p : Projection f P D) (h : p.Typed), p.value h = v

end Silmaril.Logic.Lem.Reconstruction.Language.Settings.Indexed
