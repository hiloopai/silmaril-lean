module

import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Scoped
import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Models
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
meta import Lean.Util.CollectAxioms

/-! # A refutable qualified definition and its higher-order client on both targets -/

namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Scoped.Tests
open Core Elaboration
open Pattern.Source
open scoped Shallow
set_option maxRecDepth 60000

private def src := lem_files% [
  "lib.lem" => "class (Tag 'a) val tag : 'a -> bool end
instance (Tag bool) let tag x = x end
let other (x::_) = tag x",
  "trial.lem" => "open import Lib
let consistent (unused,_,x::_) = tag x
type input = bool * bool * list bool
val leaf : (input -> bool) -> bool
let leaf f = f (true,false,[true])
let test = leaf consistent"]

variable (isa : Bool)

private def target := if isa then Surface.Target.isabelle else .hol
private def p := (Shallow.success (Standard.prepare (target isa) src.val) (by cases isa <;> lem_rfl)).val
private def inc := Pattern.Partial.Parameter.component (p isa).patterns (p isa).rules (p isa).types
private def grant : Completion.Permit (p isa).patterns (p isa).parameterRules :=
  Completion.parameter (Component.refl (D := (p isa).types) _).rules

private def b := (src.link _ _ (p isa).parameterHooks (by cases isa <;> lem_rfl)).development

private def reads (root name : String) (allow : Completion.Permit (p isa).patterns (p isa).parameterRules) : Bool :=
  (CrossTarget.Scheduled.sites (b isa).files).any fun j =>
    let hr := j.through.rules_eq.symm.trans (b isa).files.extension.rules_eq
    let hd := j.through.types_eq.symm.trans (b isa).files.extension.types_eq
    name ∈ j.pub.values && (inputReader Development.pinned
      (Scoped.install (p isa) (inc isa) root (p isa).parameterHooks allow none 24) hr hd j.install).isSome

private theorem granted : reads isa "trial.lem" "consistent" (grant isa) = true := by cases isa <;> lem_rfl
example : reads isa "trial.lem" "consistent" (fun _ => none) = false := by cases isa <;> lem_rfl
private theorem isolated : reads isa "trial.lem" "other" (grant isa) = false := by cases isa <;> lem_rfl
example : reads isa "lib.lem" "other" (grant isa) = true := by cases isa <;> lem_rfl

-- Calling the installed definition needs no fresh permission to complete a pattern.
private theorem received : reads isa "trial.lem" "test" (fun _ => none) = true := by cases isa <;> lem_rfl

private def tag : Class := ⟨["Lib","Tag"], [("tag", .arr (.param 0) .bool)], false⟩
private def spec : Qualified :=
  ⟨⟨3, .arr (.prod (.param 0) (.prod (.param 1) (.list (.param 2)))) .bool⟩, [⟨tag,2⟩]⟩

private def consistent := (Shallow.value? (b isa) ["Trial","consistent"] spec.lower).get (by cases isa <;> lem_rfl)

variable (δ : TyEnv 3) (d : ((δ 2).carrier → Bool) × Bool) (x : (δ 0).carrier) (y : (δ 1).carrier)

private theorem hit (z : (δ 2).carrier) (zs : List (δ 2).carrier) :
    (consistent isa).apply δ d (x, y, z :: zs) = d.1 z := by cases isa <;> lem_rfl

private theorem miss : (consistent isa).apply δ d (x, y, []) = false := by cases isa <;> lem_rfl

private def test := (Shallow.value? (b isa) ["Trial","test"] ⟨0, .bool⟩).get (by cases isa <;> lem_rfl)

example : (test isa).apply Fin.elim0 = true := by cases isa <;> lem_rfl

run_cmd do
  for n in [``granted, ``isolated, ``received, ``hit, ``miss, ``Scoped.denotes, ``Received.Operand.evidence_unique] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Scoped.Tests
