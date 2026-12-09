module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Guard13.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms
import Std.Data.String.ToInt
import Std.Data.String.ToNat
import all Init.Data.Nat.ToString

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Guard13

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC
open TypedOr Replay
open Scoped.Guard13

private theorem read23 : "23".toInt? = some 23 := by
  apply String.toInt?_eq_some_of_toNat?_eq_some
  have h : "23".isNat = true := by rw [String.isNat_iff]; decide +kernel
  rw [String.toNat?_eq_some_ofDigitChars h]
  decide +kernel

private theorem pointer_agrees (m : Model) :
    eval m pointerEq ↔ pnviDenote m edgePointer = pnviDenote m targetPointer := by
  change (if pnviSort = boolSort then _ else equalObjects m pnviSort edgePointer targetPointer) ↔ _
  have hb : pnviSort ≠ boolSort := by decide
  have hi : pnviSort ≠ intSort := by decide
  have hl : pnviSort ≠ loadedSort := by decide
  simp [hb,hi,hl,equalObjects]

private theorem load_agrees (m : Model) : eval m loadedEq ↔ loadedDenote m edgeLoaded = .specified 23 := by
  change (if loadedSort = boolSort then _ else equalObjects m loadedSort edgeLoaded (specifiedTerm literal23)) ↔ _
  have hb : loadedSort ≠ boolSort := by decide
  simp [hb,equalObjects,specifiedTerm,loadedDenote,literal23,intSort,intDenote,read23]

theorem source_agrees (m : Model) : eval m installed ↔ ¬ eval m guardTerm ∨ Bindings m := by
  change (¬ eval m guardTerm ∨ ((eval m pointerEq ∧ eval m loadedEq ∧ True) ∨ False)) ↔ _
  simp [Bindings,pointer_agrees,load_agrees]

theorem sound {dag asserted wire : ByteArray} {r : Scoped.Result}
    (h : Scoped.validate dag asserted wire = some r) (l : Linked r wire) (m : Model)
    (source : ¬ eval m guardTerm ∨ Bindings m) : eval m result := by
  have inputs : InputsOn r.packet m r.sources := by
    rw [l.support]
    intro s hs ref t hr ht
    have es : s = .slot 130 := by simpa using hs
    subst s
    rw [l.sourceRef] at hr
    cases hr
    rw [l.sourceTerm] at ht
    cases ht
    exact (source_agrees m).mpr source
  obtain ⟨t,ht,hold⟩ := Scoped.validate_sound_on h inputs
  rw [l.resultTerm] at ht
  cases ht
  exact hold

theorem when_guard {dag asserted wire : ByteArray} {r : Scoped.Result}
    (h : Scoped.validate dag asserted wire = some r) (l : Linked r wire) (m : Model)
    (source : ¬ eval m guardTerm ∨ Bindings m) (active : eval m guardTerm) : eval m denied := by
  have concluded := sound h l m source
  change ¬ eval m guardTerm ∨ eval m denied ∨ False at concluded
  rcases concluded with nope | yes | impossible
  · exact (nope active).elim
  · exact yes
  · exact impossible.elim

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Guard13
