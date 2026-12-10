module

import Silmaril.Logic.Lem.Library.Collections.Map.Thms
import Silmaril.Logic.Lem.Datatype.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Collections.Map.Thms
meta import Silmaril.Logic.Lem.Datatype.Adapter.Defs

/-! # A protected carrier becomes visible through the actual opaque declaration -/

namespace Silmaril.Logic.Lem.Library.Collections

open Core Elaboration

private def m := Map.insert 4 true (Map.insert 2 false Map.empty)
private def n := Map.insert 4 false (Map.insert 3 true Map.empty)

#guard [2, 3, 4, 5].map (Map.prefer m n) == [some false, some true, some true, none]
#guard Map.prefer n m 4 == some false
#guard Map.delete 4 (Map.prefer m n) 4 == none
#guard Map.image (fun k x => if x then k else k + 1) m 2 == some 3

-- The type declaration is from pinned library/map.lem (NOTICES/Lem/LICENSE).
private def inputs : Sources := [
  ("client.lem", "import Map
    val keep : Map.map nat bool -> Map.map nat bool
    let keep table = table"),
  ("map.lem", "type map 'k 'v")]

private def test (t : Surface.Target) (ss : Sources) : Check Bool := do
  let fs ← parseSources ss
  let base := TypeModel.unit.bind mapHead mapMeaning
  let .ok q := Datatype.Adapter.prepareOver t base fs [mapHead] | reject default "invalid map head"
  let P := q.plan
  let h : Maps P.types := (q.agrees mapHead (by simp)).trans (maps_bind .unit)
  let .ok x := linkFilesWith _ _ (P.adapter t).hooks fs | reject default "map interface did not link"
  let some ⟨sig, c⟩ := x.world.lookup ["Client","keep"] | reject default "missing import"
  let ty : Ty 0 := mapTy .nat .bool
  if he : sig = ⟨0, .arr ty ty⟩ then
    let f := x.world.runtimeAt (D := P.types) x.files.extension.types_eq ⟨0, .arr ty ty⟩ (he ▸ c) Fin.elim0
    let eq : @Val 0 P.types Fin.elim0 ty = Map.Table Nat Bool := h.carrier Fin.elim0 .nat .bool
    let out := cast eq (f (cast eq.symm m))
    return out 2 == some false && out 4 == some true && (out 0).isNone
  else reject default "incorrect imported scheme"

#guard [Surface.Target.hol, .isabelle].all fun t => (test t inputs).toOption == some true
#guard !(test .hol [inputs[0]!, ("map.lem", "")]).isOk
#guard !(test .isabelle [inputs[0]!, ("map.lem", "type map 'k")]).isOk

end Silmaril.Logic.Lem.Library.Collections
