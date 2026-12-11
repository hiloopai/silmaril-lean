module

import Silmaril.Logic.Lem.Library.Numbers.Agreement.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Init.Data.Repr

/-! # A joint link with a signed division primitive -/

namespace Silmaril.Logic.Lem.Library.Numbers.Agreement.Tests
open CrossTarget
open scoped Shallow

private def parsed := lem_files% ["num.lem" => "type integer
val integerNegate : integer -> integer
val integerDiv : integer -> integer -> integer
declare hol      target_rep function integerDiv = infix `/`
declare isabelle target_rep function integerDiv = infix `div`"]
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

example : (Scalar.externals.filter (fun e => common e.key)).length = 34 := by lem_rfl

example (b : Core.TypeModel) :
    (retained (Rational.catalogue .isabelle () b).operations).length = 60 := by lem_rfl

example (b : Core.TypeModel) :
    (retained (Standard.realOperations .isabelle b)).length = 12 := by lem_rfl

end Silmaril.Logic.Lem.Library.Numbers.Agreement.Tests
