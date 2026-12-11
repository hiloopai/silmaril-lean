module

import Silmaril.Logic.Lem.Pattern.Source.Completion.Read
import Silmaril.Logic.Lem.Pattern.Source.Standard
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Linked
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed

/-! # Reading exact public bodies with a point on a pattern miss

The first declaration is from rems-project/lem at
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd, tests/backends/exps.lem:114.
See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Pattern.Source.Completion.Tests
open Core Elaboration Reconstruction.Expression
open scoped Shallow

set_option maxRecDepth 48000
set_option Elab.async false

private def src := lem_files% ["exps.lem" => "
let test81 (x, []) = x
val ordered : list bool -> bool
let ordered = function [x] -> x | _ :: _ -> true end
let hit = match true with true -> true end"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

variable (isa : Bool)

private def p := (Shallow.success (Standard.prepare (target isa) src.val) (by cases isa <;> lem_rfl)).val
private def m := Partial.component (p isa).patterns (p isa).rules (p isa).types
private def l := Partial.Parameter.component (p isa).patterns (p isa).pointRules (p isa).types
private def f := Partial.Function.component (p isa).patterns
  (Partial.Parameter.rules (p isa).patterns (p isa).pointRules) (p isa).types
private def inc := (m isa).trans ((l isa).trans (f isa))
private def hooks := ((p isa).functionOver ((m isa).trans (l isa))
  ((p isa).parameterOver (m isa) (p isa).pointAdapter)).hooks
private def b := (src.link _ _ (hooks isa) (by cases isa <;> lem_rfl)).development
private def grant := rows ((l isa).trans (f isa)).rules (f isa).rules
  (Component.refl (D := (p isa).types) _).rules

private def recoverAt {t r fs} (prep : Standard.Prepared t) (inc : Component prep.rules r prep.types)
    (hooks : Hooks (some r) prep.types) (d : DevelopmentWith r prep.types fs)
    (mode : Permit prep.patterns r) (name : String) (s : Elaboration.Signature) :=
  let w := d.world
  let hr := d.files.extension.rules_eq
  let hd := d.files.extension.types_eq
  let view := fun ns => resolver prep inc w hr hd ns s.params
  let L := w.listsIncludes hr rfl
  Read.definition? d ["Exps", name] s (fun ns => code (R := view ns) L)
    (fun ns => Completion.ready (R := view ns) prep.patterns r)
    (fun ns =>
      let go := synthUsing w (hooks.runGroup w hr hd) ns s.params 8
      (Completion.propose (view ns) L (Linker.lower go) mode).step) 8

private def recover := recoverAt (p isa) (inc isa) (hooks isa) (b isa)

private def pair : Elaboration.Signature := ⟨["a","b"], .arr (.prod (.param 0) (.list (.param 1))) (.param 0)⟩
private def ordered : Elaboration.Signature := ⟨[], .arr (.list .bool) .bool⟩

private def readPair := (recover isa (parameter (f isa).rules) "test81" pair).get
  (by cases isa <;> lem_rfl)

attribute [local irreducible] b p readPair

private def imp := (p isa).patternImports (inc isa) (b isa).world
  (b isa).files.extension.rules_eq (b isa).files.extension.types_eq

example : Lowers (b isa).world (readPair isa).ns pair.params [] Fin.elim0 (readPair isa).rhs.val
    pair.result ((readPair isa).value.saved (readPair isa).available).erase :=
  (readPair isa).result.lowers
    (Completion.licensed (b isa).files.extension.rules_eq (imp isa).1 (imp isa).2 _)

example (δ : TyEnv 2) (x : (δ 0).carrier) : (readPair isa).value.apply δ (x, []) = x := by
  cases isa <;> lem_rfl

example (δ : TyEnv 2) (x : (δ 0).carrier) (y : (δ 1).carrier) :
    (readPair isa).value.apply δ (x, [y]) = (δ 0).point := by
  cases isa <;> lem_rfl

example : (recover isa (fun _ => none) "test81" pair).isNone = true := by cases isa <;> lem_rfl
example : (recover isa (grant isa) "ordered" ordered).isSome = true := by cases isa <;> lem_rfl
example : (recover isa (grant isa) "hit" ⟨[], .bool⟩).isSome = true := by cases isa <;> lem_rfl
example : (recover isa (parameter (f isa).rules) "ordered" ordered).isNone = true := by cases isa <;> lem_rfl
example : (recover isa (parameter (f isa).rules) "hit" ⟨[], .bool⟩).isNone = true := by cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Pattern.Source.Completion.Tests
