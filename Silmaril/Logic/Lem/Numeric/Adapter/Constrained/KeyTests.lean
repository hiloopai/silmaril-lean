module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Resolving numeric families at equal carriers with distinct source types -/

namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained.KeyTests

private def source := "
class (Tag 'a) val tag : 'a -> bool end
instance forall 'a 'b. (Tag ('a * 'b)) let tag x = false end
instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x = true end

val first [`which`] : forall 'a ''w. Tag 'a; ''w >= 1 => vector 'a ''w -> 'a -> bool
let first v x = tag v.[0]
val only : forall 'a ''w. Tag 'a; ''w >= 1 => vector 'a ''w -> bool
let only v = tag v.[0]

val test [`plain`] : forall 'a ''w. ''w >= 1 => vector 'a ''w -> 'a -> bool
let test v x = true

val nested : bool * (bool * bool)
let nested = (true,(true,true))
val flat : bool * bool * bool
let flat = (true,true,true)
val use : (bool * bool * bool) -> bool
let use x = first [|x|] x
val plainUse : (bool * (bool * bool)) -> bool
let plainUse x = plain [|x|] x
val byVector : vector (bool * bool * bool) 2 -> bool
let byVector v = first (v.[1 .. 2]) v.[0]
"

private def run (t : Surface.Target) (src : String) : Elaboration.Check (List Bool) :=
  (Standard.linkSources t [("keys.lem", source)]).bind fun d =>
    (Standard.linkAfter d [("caller.lem", "open import Keys " ++ src)]).map
      fun b => b.development.claims.map Elaboration.Claim.run

private def calls := "
assert a : first [|flat; flat|] flat
assert b : which [|nested|] Keys.nested
assert c : Keys.which ([|flat;flat|].[1 .. 2]) ([|flat|].[0])
assert d : let x = flat in let x = nested in which [|x|] x
assert e : use flat
assert f : first [|(true,true,true)|] flat
assert g : plainUse nested
assert h : Keys.test [|flat|] flat
assert i : only ([|flat;flat|].[1 .. 2])
assert j : only ([|nested;nested|].[1 .. 2])
"

private def conflicts := [
  "let v = [|flat; nested|] in true",
  "plain [|flat|] nested",
  "Keys.test [|flat; nested|] flat",
  "first [|flat|] nested",
  "which [|nested|] flat",
  "first [|flat; nested|] flat",
  "first ([|nested; flat|].[1 .. 2]) flat",
  "first [|flat|] (nested : bool * bool * bool)",
  "first ([|flat|].[0 .. 0]) flat",
  "first [|flat|] ([|flat|].[1])"]

private def imports (t : Surface.Target) : Bool :=
  let path := fun x => (⟨⟨default, "Keys"⟩, [⟨default, x⟩]⟩ : Surface.Path)
  let carrier : Core.Ty 0 := .prod .bool (.prod .bool .bool)
  let ty : Core.Ty 0 := .arr (Vector.vec carrier 1) (.arr carrier .bool)
  match Standard.linkSources t [("keys.lem", source)] with
  | .ok d => (d.specialize (path "plain") [1] [carrier] ty).isOk &&
      !(d.specializeQualified (path "which") [1] [carrier] ty).isOk
  | .error _ => false

#guard [Surface.Target.hol, .isabelle].all fun t =>
  imports t &&
  (run t calls).toOption == some [true, false, true, false, true, true, true, true, true, false] &&
  (run t "let same = [|flat; flat|]").isOk &&
  !(run t "let different = [|flat; nested|]").isOk &&
  !(run t "val mismatch : vector (bool * bool * bool) 1 -> bool let mismatch v = first v nested").isOk &&
  conflicts.all fun c => !(run t ("assert bad : " ++ c)).isOk

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained.KeyTests
