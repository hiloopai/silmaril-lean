module

public import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Scoped type-only declarations through the ordinary source linker -/

namespace Silmaril.Logic.Lem.Elaboration.Unavailable.Tests
open Core

private def run (ss : Sources) (t := Surface.Target.hol) :=
  linkSourcesWith (rules t) TypeModel.unit (adapter t _).hooks ss

private def original := "module M = struct
  val (++) [`add`] : forall 'a. 'a -> 'a -> bool
  declare ascii_rep function add = `alsoAdd`
  let {isabelle} (++) a b = true
  declare hol target_rep function alsoAdd =
end"

private def imports : Sources :=
  [("b.lem", "import A
    module N = A.M
    declare ascii_rep function N.add = `third`"), ("a.lem", original)]

private def throughImports : Bool := Id.run do
  let .ok d := run imports | return false
  let b := d.development
  let k := ["A", "M", "++"]
  let ns := publicNames b.exports
  let sig : Signature := ⟨["a"], .arr (.param 0) (.arr (.param 0) .bool)⟩
  let some m := b.exports.lookup "B" | return false
  return b.world.vacant k && b.separated && decide (ns.unavailableAt k = some sig) &&
    decide (m.exports.unavailable k = some sig.scheme) &&
    [["A","M","++"], ["A","M","add"], ["B","N","alsoAdd"], ["B","third"]].all
      (fun path => ((ns.resolve default path).toOption.map Subtype.val) == some k)

#guard throughImports

end Silmaril.Logic.Lem.Elaboration.Unavailable.Tests
