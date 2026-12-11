module

public import Silmaril.Logic.Lem.Pattern.Partial.Standard
public import Silmaril.Logic.Lem.Shallow.Targets
import Silmaril.Logic.Lem.Library.Standard.Numeral.Thms
import all Silmaril.Logic.Lem.Library.Standard.Numeral.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed

/-! # Two named patterns with different domains

Declarations from tests/backends/exps.lem lines 53 and 114 at
rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
Reduced imports. See NOTICES/Lem/LICENSE.
-/

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Exps
open Core Elaboration
open HOL4.FromLem.Family (Vocabulary)
open scoped Shallow

set_option maxRecDepth 48000
set_option Elab.async false

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

def files := lem_files% [
  "maybe.lem" => "type maybe 'a = Nothing | Just of 'a",
  "num.lem" => "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
    val natFromNumeral : numeral -> nat
    instance (Numeral nat) let fromNumeral n = natFromNumeral n end",
  "pervasives_extra.lem" => "include import Num Maybe",
  "exps.lem" => "open import Pervasives_extra
let test67a = let Just (x : nat) = Just (2:nat) in x"]

def pairFiles := lem_files% ["exps.lem" => "let test81 (x, []) = x"]

variable (isa : Bool)

def strict := files.standard (target isa) (by cases isa <;> lem_rfl)
def letRef := (Shallow.value? (strict isa).development ["Exps", "test67a"] ⟨0, .nat⟩).get
  (by cases isa <;> lem_rfl)
def test67a : Nat := (letRef isa).apply Fin.elim0

section
open Library.Standard.Numeral
attribute [local irreducible] strict

private def world := (locate (strict isa) fun
  | .definition key .. => key == ["Exps", "test67a"]
  | _ => false).get (by cases isa <;> lem_rfl)

private def fromRef := (Shallow.value? (strict isa).development op.key op.scheme).get
  (by cases isa <;> lem_rfl)
private def empty : TyEnv 0 := fun _ => ⟨Bool, false⟩
private theorem literal : test67a isa = number (strict isa) (fromRef isa) (world isa) empty Fin.elim0 2 := by
  cases isa <;> lem_rfl

theorem just_value : test67a isa = 2 :=
  (literal isa).trans (number_eq _ _ (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl) _ _ _ _)

end

def plan := (Shallow.success (Standard.prepare (target isa) pairFiles.val) (by cases isa <;> lem_rfl)).val
def partialPair := pairFiles.link (plan isa).parameterRules (plan isa).types (plan isa).parameterHooks
  (by cases isa <;> lem_rfl)

abbrev signature : Scheme := ⟨2, .arr (.prod (.param 0) (.list (.param 1))) (.param 0)⟩
def pairRef := (Shallow.value? (partialPair isa).development ["Exps", "test81"] signature).get
  (by cases isa <;> lem_rfl)

def test81 (δ : TyEnv 2) : (δ 0).carrier × List (δ 1).carrier → (δ 0).carrier :=
  (pairRef isa).apply δ

theorem strict_rejects : (Standard.linkFiles (target isa) pairFiles.val).isOk = false := by
  cases isa <;> lem_rfl

theorem point_rejects :
    (linkFilesWith (plan isa).pointRules (plan isa).types (plan isa).pointHooks pairFiles.val).isOk = false := by
  cases isa <;> lem_rfl

theorem pair_hit (δ : TyEnv 2) (x : (δ 0).carrier) : test81 isa δ (x, []) = x := by
  cases isa <;> lem_rfl

/-- This equation is specific to the optional logical completion. -/
theorem pair_miss (δ : TyEnv 2) (x : (δ 0).carrier) (y : (δ 1).carrier) (ys : List (δ 1).carrier) :
    test81 isa δ (x, y :: ys) = (δ 0).point := by cases isa <;> lem_rfl

theorem let_saved : ((strict isa).development.world.bodyAt (letRef isa).key).isSome := by cases isa <;> lem_rfl
theorem pair_saved : ((partialPair isa).development.world.bodyAt (pairRef isa).key).isSome := by cases isa <;> lem_rfl

theorem let_targets (B : Vocabulary 0) :
    (letRef isa).readHOL4 (let_saved isa) B "test67a" Fin.elim0 = (2 : Nat) ∧
    (letRef isa).readIsabelle (let_saved isa) Fin.elim0 = (2 : Nat) :=
  ⟨((letRef isa).readHOL4_eq ..).trans (just_value isa), ((letRef isa).readIsabelle_eq ..).trans (just_value isa)⟩

theorem pair_targets (B : Vocabulary 2) (δ : TyEnv 2) :
    (pairRef isa).readHOL4 (pair_saved isa) B "test81" δ = test81 isa δ ∧
    (pairRef isa).readIsabelle (pair_saved isa) δ = test81 isa δ :=
  ⟨(pairRef isa).readHOL4_eq .., (pairRef isa).readIsabelle_eq ..⟩

end Silmaril.Logic.Lem.Pattern.Partial.Exps
