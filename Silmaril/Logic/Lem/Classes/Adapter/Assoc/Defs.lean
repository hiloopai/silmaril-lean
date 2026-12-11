module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Defs
public import Silmaril.Logic.Lem.Library.Structural.Views
public import Silmaril.Logic.Lem.Standard.Variant.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The unsigned association-list lookup in OCaml Light -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Assoc
open Core Library.Structural
open Recursion.Spine.Ordered.Qualified.Lists (bare structural target supply)
open scoped Shallow
set_option maxRecDepth 60000

/-- Excerpts of Maybe and Caml_typedef at reMs Lem
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE.
The client imports its two dependencies directly. -/
def files := lem_files% [
  "maybe.lem" => "type maybe 'a =
  | Nothing
  | Just of 'a",
  "caml_typedef.lem" => "open import Basic_classes Maybe
let rec list_assoc_option x0 xys =
  match xys with
  | [] -> Nothing
  | (x,y)::xys' -> if x0=x then Just y else list_assoc_option x0 xys'
  end"]

open Recursion.Spine.Ordered.Qualified in
def sources (inlineEq : Bool) : Elaboration.Sources :=
  (if inlineEq then Lists.files structural else Lists.files bare) ++ Lists.files files

def input : (inlineEq : Bool) → Shallow.Parsed (sources inlineEq)
  | false => bare.append files
  | true => structural.append files

def key := ["Caml_typedef", "list_assoc_option"]
def result : Ty 2 := Maybe.ty (.param 1)
def signature : Qualified :=
  ⟨⟨2, .arr (.param 0) (.arr (.list (.prod (.param 0) (.param 1))) result)⟩, [⟨Library.Lists.eqClass, 0⟩]⟩

noncomputable section
variable (isa inlineEq : Bool)

def program := (input inlineEq).standardWith (target isa) (supply inlineEq)
  (by cases isa <;> cases inlineEq <;> lem_rfl)

def names := Elaboration.publicNames (program isa inlineEq).development.exports

def context :=
  let p := program isa inlineEq
  let notes := p.prepared.classes.readNotes (w := p.development.world) p.development.files.extension.rules_eq
  (inventory notes (names isa inlineEq)).context

def lookup := (Shallow.value? (program isa inlineEq).development key signature.lower).get
  (by cases isa <;> cases inlineEq <;> lem_rfl)

abbrev plan := (program isa inlineEq).prepared.groups

/-- Identify the actual allocated variant and its two linked constructors. -/
def variant := (Standard.Variant.exports? (program isa inlineEq) Maybe.schema).get
  (by cases isa <;> cases inlineEq <;> lem_rfl)

def rep (δ : TyEnv 2) : Option (δ 1).carrier ≃ @Val _ (plan isa inlineEq).types δ result :=
  let h : (Maybe.group (variant isa inlineEq).val).Realizes (plan isa inlineEq).types :=
    Eq.mp (congrArg (Maybe.group (variant isa inlineEq).val).Realizes
      (program isa inlineEq).development.files.extension.types_eq) (variant isa inlineEq).property.layout
  (Maybe.view h (fun _ => δ 1)).symm

end
end Silmaril.Logic.Lem.Classes.Adapter.Assoc
