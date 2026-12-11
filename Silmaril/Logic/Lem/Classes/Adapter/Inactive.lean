module

public import Silmaril.Logic.Lem.Classes.Adapter.Body
public import Silmaril.Logic.Lem.Classes.Adapter.Private

/-! # Checking instance fields unavailable on the selected target -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core
open Elaboration (World Namespace Key Check reject)

/-- Keep the instance head and its ordered prerequisites. Only the
fields of the result dictionary disappear. -/
def emptyProfile (p : Profile) : Profile := { p with cls := emptyClass p.cls }

def emptyBody {F : Fragment} (p : Profile) : Body F (emptyProfile p).builder.lower :=
  abstractArgs (p.spec.domains Ty.param) (.bool true)

/-- Extra symbols indexed by canonical key and scheme, confined to the
typing judgment for inactive bodies. They never enter the linked world. -/
def privateNames : Fragment := ⟨fun _ => Key⟩

def checkWorld (w : World) : World :=
  w.batch (F := privateNames) (fun _ => none) (letI := w.types; fun s _ δ => (s.body.denote δ).point)
    (fun [_] s _ δ => (s.body.denote δ).point)

/-- Resolve a private method at its original type. Even when the
dictionary is empty, this use must discharge the class constraint. -/
def Context.checkNames (ctx : Context) (w : World) (ns : Namespace) (unavailable : Key → Option Scheme) :
    Link.Globals (w.frag.sum privateNames) := fun k =>
  match ctx.inactive.lookup k with
  | some ⟨c, i⟩ =>
    let q : Qualified := ⟨⟨1, (c.methods.get i).2⟩, [⟨ctx.carrierClass c, 0⟩]⟩
    some ⟨_, .qualified q (.inr k)⟩
  | none =>
    match ctx.names w k with
    | some e => some (e.map (Symbol.map Hom.left))
    | none => do
      let s ← unavailable k
      let q ← ctx.privateSpec ns k s
      return ⟨_, .qualified q (.inr k)⟩

def Context.checkView (ctx : Context) (w : World) (ns : Namespace) (unavailable : Key → Option Scheme) :=
  Link.view (checkWorld w) (ctx.checkNames w ns unavailable)

/-- A private field must type-check, including the original dictionary
requirements. Its checking signature is never used for an active field. -/
def InactiveField (w : World) (ctx : Context) (ns : Namespace) (unavailable : Key → Option Scheme)
    (v : Source.ParsedInstance) (B : Backend w.frag) (i : v.profile.cls.Field) : Prop :=
  ∃ (t : Term (source (w.frag.sum privateNames)) Fin.elim0 (v.profile.cls.field v.profile.spec.plain.body i)), ∃ u,
    TypedAt (ctx.checkView w ns unavailable) (ctx.inactiveScope ns) v.params (v.bodies i).val _ t ∧
    Inserts (B.map Hom.left) v.profile.spec t u

def checkInactiveField (w : World) (ctx : Context) (ns : Namespace) (unavailable : Key → Option Scheme)
    (v : Source.ParsedInstance) (B : Backend w.frag) (i : v.profile.cls.Field) (fuel : Nat) :
    Check (PLift (InactiveField w ctx ns unavailable v B i)) := do
  let ext := B.map (Hom.left (G := privateNames))
  let view := ctx.checkView w ns unavailable
  let scope := ctx.inactiveScope ns
  let r := v.profile
  let ⟨t, ht⟩ ← checkAt view scope v.params (v.bodies i) fuel (r.cls.field r.spec.plain.body i)
  let ⟨hc⟩ ← requireClear (v.bodies i).span (clearUses t)
  match h : ext.body r.spec t with
  | none => reject (v.bodies i).span "missing prerequisite of inactive method"
  | some u => return ⟨t, u, ht, hc, ext.translate_sound h⟩

/-- Every original field admits a typed body and dictionary insertion
using only the preceding factories and the declared prerequisites. -/
def InactiveFields (w : World) (ctx : Context) (ns : Namespace) (unavailable : Key → Option Scheme)
    (v : Source.ParsedInstance) : Prop :=
  ∃ (B : Backend w.frag), B.data = w.data ∧ Installed w ctx.factories B.instances ∧
    ∀ i, InactiveField w ctx ns unavailable v B i

def checkInactive (w : World) (ctx : Context) (ns : Namespace) (unavailable : Key → Option Scheme)
    (v : Source.ParsedInstance) (span : Surface.Span) (fuel : Nat) :
    Check (PLift (InactiveFields w ctx ns unavailable v)) := do
  let some ⟨rs, hr⟩ := load w ctx.factories | reject span "invalid class instance table"
  let B : Backend w.frag := ⟨w.data, rs, fuel⟩
  let fields ← Elaboration.gather (fun i => checkInactiveField w ctx ns unavailable v B i fuel)
  return ⟨B, rfl, hr, fun i => (fields i).down⟩

end Silmaril.Logic.Lem.Classes.Adapter
