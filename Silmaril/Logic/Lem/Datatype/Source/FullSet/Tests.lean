module

import Silmaril.Logic.Lem.Datatype.Source.FullSet.Thms
import all Silmaril.Logic.Lem.Datatype.Source.Check
import all Silmaril.Logic.Lem.Datatype.Source.Types.Check
import all Silmaril.Logic.Lem.Shallow.Notation
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # A well-formed field with no injective constructor in the full-set model -/

namespace Silmaril.Logic.Lem.Datatype.Source.FullSet.Tests
open Core
open scoped Shallow

/-- Manual display 48, rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd,
doc/built-doc/lem-manual.html lines 768–769. See NOTICES/Lem/LICENSE. -/
private def input := lem_files% ["display48.lem" => "type tree 'a =
  | Node of set ('a * tree 'a)"]

private def initial := Env.initial.external [] "set" ⟨[.ty], ["a"], []⟩
private def path := ["Display48"]

/-- Keep the same field that the declaration and type checkers read. -/
private structure Witness where
  file : Surface.File
  decl : Surface.Decl
  tree : Surface.TypeDef
  ctor : Surface.Name
  field : Surface.Ty
  env : Env
  ty : (profile tree.params).Ty
  files : input.val = [file]
  decls : file.decls = [decl]
  node : decl.val = .types [tree]
  variant : tree.body = .variant [(ctor, [field])]
  declared : DeclaresAll path initial [tree] env
  formed : Forms env (profile tree.params) field.val (.ty ty)
  detected : (label? (.named ((profile tree.params).head path tree.name.val) Adapter.anchor Ty.param)
    (ty.erase Adapter.anchor)).isSome

private def inspect : Option Witness :=
  match files : input.val with
  | [file] => match decls : file.decls with
    | [decl] => match node : decl.val with
      | .types [tree] => match variant : tree.body with
        | .variant [(ctor, [field])] => do
          let ⟨env, declared⟩ ← (declareAll path initial [tree]).toOption
          let ⟨ty, formed⟩ ← (lowerType env (profile tree.params) field).toOption
          let self := Ty.named ((profile tree.params).head path tree.name.val) Adapter.anchor Ty.param
          if detected : (label? self (ty.erase Adapter.anchor)).isSome then
            return ⟨file, decl, tree, ctor, field, env, ty, files, decls, node, variant, declared, formed, detected⟩
          else none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

set_option maxRecDepth 30000 in
private def checked : Witness := inspect.get (by decide +kernel)

private def Witness.Excluded (w : Witness) : Prop :=
  ∀ {D : TypeModel}, Sugar.Sets.Realizes D → ∀ (δ : TyEnv (profile w.tree.params).types.length)
    (node : Val δ (w.ty.erase Adapter.anchor) →
      Val δ (.named ((profile w.tree.params).head path w.tree.name.val) Adapter.anchor Ty.param)),
    ¬Function.Injective node

private theorem Witness.excluded (w : Witness) : w.Excluded :=
  fun full δ node => rejected full δ w.detected node

example : checked.Excluded := checked.excluded

#guard [Surface.Target.hol, .isabelle].all fun t =>
  match Lem.Standard.linkFiles t input.val with
  | .error e => e.span.start.line == 2 && e.span.start.column == 13 && e.message == obstruction
  | .ok _ => false

-- Look through an abbreviation, without assigning our interpretation
-- to a lexical spelling alone. Unknown fields fail type formation first.
private def errorFor (src : String) : Option String :=
  match Lem.Standard.linkSources .hol [("layer.lem", src)] with
  | .error e => some e.message
  | .ok _ => none

#guard errorFor "type layer 'b = set 'b type t = | Tag of layer (bool * t)" == some obstruction
#guard errorFor "type t = | Tag of set (missing * t)" != some obstruction

private def self : Ty 1 := .named ⟨path, "tree", 1, 0⟩ Fin.elim0 Ty.param
private def pair := Ty.prod (.param 0) self

#guard (label? self (Sugar.Sets.ty pair)).isSome
#guard (label? self (.named ⟨["Local"], "set", 1, 0⟩ Fin.elim0 (fun _ => pair))).isNone
#guard (label? self (.list pair)).isNone
#guard (label? self (Sugar.Sets.ty (.prod (.param 0) (.named ⟨path, "tree", 1, 0⟩ Fin.elim0 (fun _ => .bool))))).isNone

end Silmaril.Logic.Lem.Datatype.Source.FullSet.Tests
