module

import Silmaril.Logic.Lem.Library.Word.Compatibility.Recovery.Thms
meta import Silmaril.Logic.Lem.Library.Word.Compatibility.Recovery.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Kernel example and rejection controls for explicit HOL4 word recovery -/

namespace Silmaril.Logic.Lem.Library.Word.Compatibility.Recovery.Tests
open Elaboration Shallow
open scoped Shallow
set_option maxRecDepth 30000
set_option Elab.async false

-- A minimal source block, including a second, unrequested operation.
private def files := lem_files% [
  "num.lem" => "type int32",
  "bitwiseCompatibility.lem" => "open import Num
type word = int32
val (lxor) : word -> word -> word
declare isabelle target_rep function (lxor) = `bitXOR`
val (lor) : word -> word -> word
declare isabelle target_rep function (lor) = `bitOR`"]

private abbrev op := Symbol.compat32 (.logic .lxor)
private def p := (success (Standard.prepare .hol files.val) (by lem_rfl)).val
private def b := (success (linkFilesWith _ _ (adapter [.logic .lxor] p).hooks files.val) (by lem_rfl)).val
private def v := (Shallow.value? b op.key op.scheme).get (by lem_rfl)

private theorem example_value : HEq (v.apply Fin.elim0) (fun x y : BitVec 32 => x ^^^ y) :=
  (lxor p b (fun _ _ _ _ _ _ _ _ h => h) (by lem_rfl) v (by lem_rfl)).2

example : b.world.lookup ["BitwiseCompatibility", "lor"] = none := by lem_rfl
example : (files.standard .hol (by lem_rfl)).development.world.lookup op.key = none := by lem_rfl

private def diagnostic? (text : String) : Option String := do
  let fs ← (parseSources [("num.lem", "type int32"), ("bitwiseCompatibility.lem", text)]).toOption
  let .ok cfg := Standard.prepare .hol fs | none
  match linkFilesWith _ _ (adapter [.logic .lxor] cfg).hooks fs with
  | .error e => some e.message
  | .ok _ => none

private def source := "open import Num val (lxor) : int32 -> int32 -> int32
declare isabelle target_rep function (lxor) = `bitXOR`"

#guard diagnostic? (source.replace "int32" "nat") == some "conflicting word external or signature"
#guard diagnostic? (source.replace "bitXOR" "bitAND") ==
  some "word external needs its class inventory or matching printer"
#guard diagnostic? (source ++ "\ndeclare hol target_rep function (lxor) = `word_xor`") ==
  some "ineligible HOL4 compatibility interpretation"
#guard diagnostic? (source ++ "\nlet (lxor) a b = b") == some "duplicate active definition of \"lxor\""

run_elab do
  for n in [``excludes, ``installed, ``agree, ``lxor, ``certify?, ``Certified.targets, ``example_value] do
    for a in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} uses unexpected axiom {a}"

end Silmaril.Logic.Lem.Library.Word.Compatibility.Recovery.Tests
