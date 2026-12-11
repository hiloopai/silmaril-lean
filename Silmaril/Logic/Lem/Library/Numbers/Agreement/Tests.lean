module

import Silmaril.Logic.Lem.Library.Numbers.Agreement.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Init.Data.Repr

/-! # Jointly link shared division and the four HOL4-only operations with a re-export -/

namespace Silmaril.Logic.Lem.Library.Numbers.Agreement.Tests
open CrossTarget
open scoped Shallow

private def parsed := lem_files% ["num.lem" => "type natural type integer
val integerNegate : integer -> integer
val integerDiv : integer -> integer -> integer
declare hol      target_rep function integerDiv = infix `/`
declare isabelle target_rep function integerDiv = infix `div`",
  "num_extra.lem" => "open import Num
open import {hol} `ASCIInumbersTheory`
val naturalOfString : string -> natural
declare compile_message naturalOfString = \"naturalOfString can fail, potentially with an exception, if the string cannot be parsed\"
declare hol target_rep function naturalOfString = `toNum`
val integerDiv_t: integer -> integer -> integer
declare hol target_rep function integerDiv_t = `$/`
val integerRem_t: integer -> integer -> integer
declare hol target_rep function integerRem_t = `$%`
val integerRem_f: integer -> integer -> integer
declare hol target_rep function integerRem_f = `$%`",
  "client.lem" => "include import Num_extra"]
private def sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) parsed
private def h : Standard.Linked .hol sources := lem_standard% parsed .hol
private def i : Standard.Linked .isabelle sources := lem_standard% parsed .isabelle
private def cert := Shallow.success (compare h i true) (by lem_rfl)
private def linked : Linked sources true := ⟨h, i, cert.val.down⟩

example : linkSources sources true = .ok linked :=
  (linkSources_iff linked).mpr ⟨parsed.standard_ok _, parsed.standard_ok _⟩

private theorem carriers : linked.hol.prepared.types = linked.isa.prepared.types := by lem_rfl
private theorem reals : linked.hol.prepared.reals?.isSome = linked.isa.prepared.reals?.isSome := by lem_rfl
private theorem installed : admitted linked.hol linked.isa ["Num", "integerDiv"] = true := by lem_rfl

example : ∃ s, ∃ c : (fragment linked.hol linked.isa).Const s, c.key = ["Num", "integerDiv"] :=
  binding linked.hol linked.isa carriers reals installed

example : admitted linked.hol linked.isa ["Num", "integerNegate"] = true := by lem_rfl
example : admitted linked.hol linked.isa ["Num", "integerMod"] = false := by lem_rfl
example : common ["Num", "realSqrt"] = false := by decide
example : common ["Num_extra", "integerDiv_t"] = false := by decide

private theorem one : holOnly linked ["Num_extra", "integerDiv_t"] = true := by lem_rfl

example : (world linked.isa).lookup ["Num_extra", "integerDiv_t"] = none :=
  (holOnly_absent linked one (.id _)).1

private def address := Shallow.success ((exports linked.hol).resolve default ["Client", "integerDiv_t"]) (by lem_rfl)
private theorem address_key : address.val.val = ["Num_extra", "integerDiv_t"] := by lem_rfl

example : (linked.require ["Client", "integerDiv_t"]).isOk = false :=
  holOnly_refuse linked one (address_key ▸ address.val.property) default

example : ((exports linked.isa).resolve default ["Client", "integerDiv_t"]).toOption.map Subtype.val =
    some ["Num_extra", "integerDiv_t"] := by lem_rfl

example : (linked.require ["Num", "integerDiv"]).isOk = true := by lem_rfl
example : holOnly linked ["Num", "integerDiv"] = false := by lem_rfl
example : holOnly linked ["Num_extra", "naturalOfString"] = true := by lem_rfl
example : holOnly linked ["Num_extra", "integerRem_t"] = true := by lem_rfl
example : holOnly linked ["Num_extra", "integerRem_f"] = true := by lem_rfl
example : holOnly linked ["Num_extra", "integerRem"] = false := by lem_rfl

example : (Scalar.externals.filter (fun e => common e.key)).length = 34 := by lem_rfl

example (b : Core.TypeModel) :
    (retained (Rational.catalogue .isabelle () b).operations).length = 60 := by lem_rfl

example (b : Core.TypeModel) :
    (retained (Standard.realOperations .isabelle b)).length = 12 := by lem_rfl

end Silmaril.Logic.Lem.Library.Numbers.Agreement.Tests
