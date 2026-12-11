module

public import Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Policy

/-! # Install checked coverage routes in a shared pattern profile -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration
variable {D : TypeModel} {H : Header} {G : Group H} {F : Fragment} {M : @Model D F}
  {n : Nat} (T : Coverage.Table D) {h : Interpretation G D} (f : Pattern.Includes M h.model)

instance (i : H.Index) : Decidable (Coverage.Tracks h i T) := inferInstanceAs (Decidable (_ = _))

def Coverage.headFor (id : G.ConstructorId) : letI := observations T; Pattern.Head M n :=
  letI := observations T
  { arity := (G.layout id.1 id.2).arity
    instantiate t := do
      let inst ← arguments? (h.head id.1) t
      let b := {header := H, group := G, law := h, index := id.1, tag := id.2,
                sizes := inst.sizes, args := inst.args : Focus D n}
      if ok : Tracks h id.1 T then
        return inst.subst_eq ▸ focused T b ok f
      else none }

def Coverage.fieldFor (id : G.FieldId) (t : Ty n) :
    letI := observations T; Option (Pattern.Member M t) :=
  letI := observations T
  do
    let inst ← arguments? (h.head id.index) t
    let b := {header := H, group := G, law := h, index := id.index, tag := id.record.tag,
              sizes := inst.sizes, args := inst.args : Focus D n}
    if ok : Tracks h id.index T then
      let route := fieldRoute T b ok f id.record.single id.slot
      let m : Pattern.Member M b.self := {
        key := H.modulePath ++ [id.record.label id.slot]
        type := b.arg id.slot
        field.get := b.useOp f (.get id.slot)
        field.select u := b.get f u id.slot
        field.law _ _ _ := rfl
        field.route? := some route }
      return inst.subst_eq ▸ m
    else none

def Coverage.head {law : G.Realizes D} (ops : Pattern.Includes M law.model)
    (id : G.ConstructorId) : letI := observations T; Pattern.Head M n :=
  headFor T (h := .regular law) ops id

def Coverage.field {law : G.Realizes D} (ops : Pattern.Includes M law.model)
    (id : G.FieldId) (t : Ty n) : letI := observations T; Option (Pattern.Member M t) :=
  fieldFor T (h := .regular law) ops id t

namespace Views
variable {P : Prepared} {v : Frame} (V : Views P v)

@[instance_reducible] def observations : @Pattern.Observations v.types :=
  Coverage.observations (Coverage.table P V.types)

def coveredWith (T : Coverage.Table v.types) (ns : Namespace) {n : Nat}
    (R : @Pattern.Resolver v.types (Coverage.observations T) _ v.runtime n) :
    @Pattern.Resolver v.types (Coverage.observations T) _ v.runtime n :=
  letI := v.types
  letI := Coverage.observations T
  let ops := fun (g : Active P v.types) => includeThrough V.includes g.law.inclusion
  { R with
    head? p := match ctorKey ns p >>= P.lookupCtor V.types with
      | some ⟨g, id⟩ => some (Coverage.headFor T (ops g) id)
      | none => V.iterated? ns p <|> R.head? p
    member? p t := match fieldKey ns p >>= P.lookupField V.types with
      | some ⟨g, id⟩ => Coverage.fieldFor T (ops g) id t
      | none => R.member? p t }

def covered (ns : Namespace) {n : Nat}
    (R : @Pattern.Resolver v.types V.observations _ v.runtime n) :
    @Pattern.Resolver v.types V.observations _ v.runtime n :=
  V.coveredWith (Coverage.table P V.types) ns R

end Views
end Silmaril.Logic.Lem.Datatype.Adapter
