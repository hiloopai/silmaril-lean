module

public import Silmaril.Logic.Lem.Classes.Adapter.Dispatch
public import Silmaril.Logic.Lem.Elaboration.Layout.Defs

/-! # ASCII printer names for types and modules

The Lem manual (§7.13) admits both subjects. At revision
`3802cb04b53d5f1096a464e51ecbfb2a750a7ccd`, `src/typecheck.ml`
lines 3094–3097 leave both unimplemented. This rule treats the
spelling as presentation metadata even on an unrestricted target.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings.Ascii
open Elaboration

/-- A frozen abbreviation can have no nominal identity. In that case
retain the actual binding reached at the written path. -/
inductive Subject where
  | nominal (head : Core.TypeCtor)
  | binding (entry : Datatype.Source.Entry)
  | cls (key : Key)
  | builtin (key : Key)
  | mod (key : Key)

def subject (ns : Namespace) (kind : Surface.Component) (p : Surface.Path) : Option Subject :=
  let k := components p
  match kind with
  | .function | .field => none
  | .mod => (ns.moduleAt k).map fun m => .mod m.val.identity
  | .ty => (ns.typeAt k).map .nominal <|> (ns.typeBindingAt k).map .binding <|>
      (Classes.Adapter.classKey ns k).map .cls <|>
      if k ∈ [["bool"], ["nat"], ["list"]] then some (.builtin k) else none

structure Label (t : Surface.Target) (s : Scope) (ts : Surface.Targets)
    (kind : Surface.Component) (id : Surface.Path) (name : String) where
  selected : active t (.directive (.asciiRep ts kind id name))
  spelling : Directives.simpleAscii name
  path : validKey (components id)
  referent : Subject
  found : subject s.visible kind id = some referent

def publication (name : String) : Publication := {metadata := ["ascii_rep " ++ name]}

def read? (t : Surface.Target) (s : Scope) (ts : Surface.Targets)
    (kind : Surface.Component) (id : Surface.Path) (name : String) : Option (Label t s ts kind id name) :=
  if ok : active t (.directive (.asciiRep ts kind id name)) ∧ Directives.simpleAscii name ∧ validKey (components id) then
    match found : subject s.visible kind id with
    | none => none
    | some u => some ⟨ok.1, ok.2.1, ok.2.2, u, found⟩
  else none

theorem Label.kinds {t s ts kind id name} (h : Label t s ts kind id name) : kind = .ty ∨ kind = .mod := by
  have found := h.found
  cases kind <;> simp [subject] at *

theorem Label.unique {t s ts kind id name} (h q : Label t s ts kind id name) : h.referent = q.referent :=
  Option.some.inj (h.found.symm.trans q.found)

theorem Label.read_self {t s ts kind id name} (h : Label t s ts kind id name) :
    read? t s ts kind id name = some h := by
  obtain ⟨sel, ascii, path, target, found⟩ := h
  simp [read?, sel, ascii, path]
  split <;> grind

end Silmaril.Logic.Lem.Reconstruction.Language.Settings.Ascii
