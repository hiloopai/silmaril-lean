module

public import Silmaril.Logic.Lem.Directives.Readback.Provenance.Thms
public import Silmaril.Logic.Lem.Directives.Readback.Options
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas.Thms

/-! # Every native site and every closed assertion of the generated Maybe theory -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Readback.Provenance.Maybe
open Core Standard.VerifiedTargets.Emitted

/-- Keep the source operation separate from the native head. In HOL4,
the permuted eliminator implements cases with first. -/
structure Request where
  source : String
  op : Options.Op
  text : String
  native : {o : Options.Op // o ≠ .ne}

def requests (isa : Bool) : List Request :=
  [⟨"Just", .present, if isa then "Some" else "SOME", ⟨.present, by decide⟩⟩,
   ⟨"Nothing", .absent, if isa then "None" else "NONE", ⟨.absent, by decide⟩⟩] ++
  (if isa then [⟨"maybe", .cases, "case_option", ⟨.cases, by decide⟩⟩] else
    [⟨"maybe", .cases, "option_CASE", ⟨.first, by decide⟩⟩,
     ⟨"isJust", .isJust, "IS_SOME", ⟨.isJust, by decide⟩⟩,
     ⟨"isNothing", .isNothing, "IS_NONE", ⟨.isNothing, by decide⟩⟩]) ++
  [⟨"map", .map, if isa then "map_option" else "OPTION_MAP", ⟨.map, by decide⟩⟩,
   ⟨"bind", .bind, if isa then "Option.bind" else "OPTION_BIND", ⟨.bind, by decide⟩⟩]

def carrier (isa : Bool) : Carrier :=
  ⟨"option", [if isa then "Option" else "option", "option"], 1, "option", Options.opt⟩

/-- Also probe the logical and imported constants that have no
directive in Maybe. Equality has two distinct observed instances. -/
def supporting (isa : Bool) : List (String × Ref Options.Schemas.fragment 0) :=
  let eq := if isa then "HOL.eq" else "$="
  [(if isa then "Not" else "$~", Options.Schemas.specialize .neg (by decide)),
   (if isa then "id" else "I", Options.Schemas.specialize .id (by decide)),
   (eq, Options.Schemas.specialize .equiv (by decide)),
   (eq, Options.Schemas.specialize .eq (by decide))]

def profile (t : Surface.Target) : Profile t Options.Schemas.fragment :=
  let isa := t == .isabelle
  { owner := ["Maybe"]
    theory := if isa then "Lem_maybeAuxiliary" else "lem_maybeAuxiliary"
    name := fun x => Options.Schemas.key isa x.sym
    order := fun k _ => if k = Options.name isa (if isa then .cases else .first)
                        then Fin.revPerm else Equiv.refl _
    types := [carrier isa]
    terms := (requests isa).map (fun e => (e.text, Options.Schemas.specialize e.native.val e.native.property)) ++
      supporting isa }

variable {t : Surface.Target} {ss} (d : Standard.Linked t ss) (L : Options.Inputs d.development.world)

def owned := (Readback.selected d.development).filter (·.scope.path == ["Maybe"])

structure Operation where
  request : Request
  entry : Import (q := (profile t).names) d (Options.reader d L) (Options.ref request.op)
  owner : entry.printer.site.scope.path = ["Maybe"]
  subject : entry.printer.key = ["Maybe", request.source]
  instanceArgs : ∀ i, entry.printer.ref.args i = .bool

def Operation.site {d : Standard.Linked t ss} {L} (a : Operation d L) : Site d.development := a.entry.printer.site

/-- Zip with proofs of both projections. A missing or extra site fails. -/
def operations? (rs : List Request) (ds : List (Site d.development)) :
    Option {os : List (Operation d L) // os.map Operation.request = rs ∧ os.map Operation.site = ds} :=
  match rs, ds with
  | [], [] => some ⟨[], rfl, rfl⟩
  | r :: rs, s :: ds => do
    if h : s.scope.path = ["Maybe"] then
      let a ← Readback.Maybe.entryAt? d L (profile t).names s r.source r.op
      let os ← operations? rs ds
      let u : Operation d L :=
        ⟨r, a.val, (congrArg (fun z => z.scope.path) a.property.1).trans h, a.property.2.1, a.property.2.2⟩
      return ⟨u :: os.val, congrArg (r :: ·) os.property.1, congrArg₂ List.cons a.property.1 os.property.2⟩
    else none
  | _, _ => none

structure Links where
  ty : Carrier.Use (carrier (t == .isabelle)) (profile t) d.development Options.opt
  entries : List (Operation d L)
  requested : entries.map Operation.request = requests (t == .isabelle)
  complete : ty.site.site :: entries.map Operation.site = owned d

def links? : Option (Links d L) :=
  match h : owned d with
  | [] => none
  | s :: ds => do
    let u ← s.type? (profile t).names Options.opt Options.opt ["option", "bool"]
    if e : s.scope.path = ["Maybe"] ∧ u.val.text = "option" ∧ u.val.head.arity = 1 then
      let os ← operations? d L (requests (t == .isabelle)) ds
      let carrierUse : Carrier.Use (carrier (t == .isabelle)) (profile t) d.development Options.opt :=
        ⟨u.val, (congrArg (fun z => z.scope.path) u.property).trans e.1, List.mem_singleton_self _, e.2.1, e.2.2⟩
      return ⟨carrierUse, os.val, os.property.1, (congrArg₂ List.cons u.property os.property.2).trans h.symm⟩
    else none

structure Certificate (rows fields : List Fields) where
  batch : Batch (Options.reader d L) (profile t) rows fields
  links : Links d L

def check? (rows fields : List Fields) : Option (Certificate d L rows fields) := do
  let b ← batch? (Options.reader d L) (profile t) rows fields
  let some links := links? d L | none
  return ⟨b, links⟩

/-- The other module imports. Equality occurs at two ground types. -/
def residual := [Options.ref .neg, Options.ref .id, Options.ref .equiv, Options.ref .eq]

def nativeRefs (isa : Bool) (q : Request) := ToHOL.refs (Options.native isa (Options.ref q.op))

variable {d L rows fields} (c : Certificate d L rows fields) (K : @Model d.development.world.types Options.fragment)

def Certificate.agreement :=
  (∀ r ∈ residual, AgreesAt K (Options.model L.view) r) ∧
    ∀ e ∈ c.links.entries, e.entry.printer.Agrees d.development.world.runtime K

end Silmaril.Logic.Lem.Directives.Readback.Provenance.Maybe
