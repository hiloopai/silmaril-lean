module

import Silmaril.Logic.Lem.Library.Basic.Thms
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Silmaril.Logic.Lem.Library.Basic.Defs

/-! Check typed, open comparison bodies without executing universal quantification. -/

namespace Silmaril.Logic.Lem.Library.Basic.Tests
open Core Elaboration
open scoped Shallow
local instance : TypeModel := TypeModel.unit

private def sources := lem_files% [
  "basic_classes.lem" => "
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
declare hol      target_rep function unsafe_structural_equality = infix `=`
declare isabelle target_rep function unsafe_structural_equality = infix `=`",
  "client.lem" => "include import Basic_classes
let same (f : bool -> bool) (g : bool -> bool) = unsafe_structural_equality f g"]

private abbrev QModel := @Model .unit ⟨Indreln.Compile.Quantifier⟩

private def policy (t : Surface.Target) (Q : QModel) : Rules :=
  {rules t with basis := Basis.on Q}

private def checker (t : Surface.Target) (Q : QModel) (h : Q = Indreln.Compile.quantifierModel) :
    Hooks (some (policy t Q)) .unit :=
  hooks (t := t) ⟨rfl, by intros; assumption, by intros; assumption, by intros; assumption⟩
    (some ⟨(Basis.onSelf Q).hom, h⟩)

private def linked (t : Surface.Target) (Q : QModel) (h : Q = Indreln.Compile.quantifierModel) :=
  linkFilesWith (policy t Q) .unit (checker t Q h) sources.val

-- Success reduces without inspecting Q. Classical full quantification
-- inhabits the interface, so the typed import also exists unconditionally.
example (Q : QModel) (h : Q = Indreln.Compile.quantifierModel) :
    (linked .hol Q h).isOk = true := by lem_rfl
example (Q : QModel) (h : Q = Indreln.Compile.quantifierModel) :
    (linked .isabelle Q h).isOk = true := by lem_rfl

private noncomputable def linkedHOL := (Shallow.success (linked .hol _ rfl) (by decide +kernel)).val
private noncomputable def ref := lem_export% linkedHOL ["Client", "unsafe_structural_equality"] Op.structural.scheme
private def isStructural : Job → Bool
  | .install _ _ p => decide (p = structuralSite)
  | _ => false

private theorem hasStructural {js : List Job} (h : js.any isStructural) :
    ∃ s d, Job.install s d structuralSite ∈ js := by
  obtain ⟨j, mem, hit⟩ := List.any_eq_true.mp h
  cases j with
  | install s d p => exact ⟨s, d, (of_decide_eq_true hit : p = structuralSite) ▸ mem⟩
  | definition | claim => cases hit

private theorem structuralImport : Op.structural.Realized linkedHOL.world.frame := by
  obtain ⟨s, d, h⟩ := hasStructural (js := linkedHOL.files.jobs) (by lem_rfl)
  exact (installed linkedHOL (fun _ _ h => h.resolve_right fun ⟨_, bad⟩ => bad) h).2.2

example (f g : Nat → Bool) :
    ref.apply (fun _ => ⟨Nat → Bool, fun _ => false⟩) f g = true ↔ f = g :=
  structuralImport.shallow ref (by lem_rfl) (fun _ => ⟨Nat → Bool, fun _ => false⟩) f g

private def pair := "val pairEqualBy : forall 'a 'b. ('a -> 'a -> bool) -> ('b -> 'b -> bool) -> ('a * 'b) -> ('a * 'b) -> bool"

-- A valid infix token cannot rescue an ill-typed val or change the
-- implementation of a stored definition. A second token is an error.
private def badPrinter := lem_files% ["basic_classes.lem" => "
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
declare hol target_rep function unsafe_structural_equality = infix `<>`"]

private def twice := lem_files% ["basic_classes.lem" => "
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
declare isabelle target_rep function unsafe_structural_equality = infix `=`
declare isabelle target_rep function unsafe_structural_equality = infix `=`"]

example (Q : QModel) (h : Q = Indreln.Compile.quantifierModel) :
    (linkFilesWith (policy .hol Q) .unit (checker .hol Q h) badPrinter.val).isOk = false := by lem_rfl
example (Q : QModel) (h : Q = Indreln.Compile.quantifierModel) :
    (linkFilesWith (policy .isabelle Q) .unit (checker .isabelle Q h) twice.val).isOk = false := by lem_rfl

private def accepts (t : Surface.Target) (files : Sources) :=
  (linkSourcesWith (rules t) .unit (adapter t .unit).hooks files).isOk

#guard [Surface.Target.hol, .isabelle].all fun t =>
  accepts t [("basic_classes.lem", pair)] &&
  !accepts t [("other.lem", pair)] &&
  !accepts t [("basic_classes.lem", pair ++ "\n" ++ pair)] &&
  !accepts t [("basic_classes.lem", "val pairEqualBy : bool")] &&
  !accepts t [("basic_classes.lem", pair), ("client.lem", "open import Basic_classes let f = pairEqualBy")]

-- An arbitrary comparator can accept unequal pairs.
example : @Term.value _ .unit _ _ (@Data.model .unit) pairBy (fun _ => ⟨Bool, false⟩)
    (fun _ _ => true) (fun (x y : Bool) => x == y) (false, true) (true, true) = true := rfl

end Silmaril.Logic.Lem.Library.Basic.Tests
