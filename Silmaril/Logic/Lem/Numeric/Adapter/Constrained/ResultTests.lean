module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Expected grouping of numeric results in signed files -/

namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained.ResultTests

private def src := "
class (Tag 'a) val tag : 'a -> bool end
instance forall 'a 'b. (Tag ('a * 'b)) let tag x = false end
instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x = true end
val choose [`pick`] : forall 'a ''w. Tag 'a; ''w >= 1 => vector 'a ''w -> 'a -> 'a
let choose xs y = if tag xs.[0] then xs.[0] else y
val front : forall 'a ''w. ''w >= 1 => vector 'a ''w -> 'a
let front xs = xs.[0]
val keep : forall 'a ''w. vector 'a ''w -> vector 'a ''w
let keep xs = xs
val flat : bool * bool * bool
let flat = (true,true,true)
val nested : bool * (bool * bool)
let nested = (true,(true,true))
"

private def ok := "
val xs : vector (bool * bool * bool) 2 let xs = [|flat; flat|]
val inner : vector (bool * (bool * bool)) 1 let inner = [|nested|]
val part : vector (bool * bool * bool) 1 let part = xs.[1 .. 2]
val endPos : vector (bool * bool * bool) 0 let endPos = xs.[2 .. 2]
val nilVec : vector (bool * (bool * bool)) 0 let nilVec = [||]
val one : bool * bool * bool let one = part.[0]
val two : bool * (bool * bool) let two = inner.[0]
val a : bool * bool * bool let a = (Provider.front) [|flat|]
val b : bool * (bool * bool) let b = pick inner (false,(false,false))
val c : bool * bool * bool let c = choose (xs.[1 .. 2]) (false,false,false)
val kept : vector (bool * (bool * bool)) 1 let kept = keep inner
val bind : bool * bool * bool let bind = let tmp = keep xs in tmp.[1]
val getTwo : (bool * (bool * bool)) -> bool let getTwo (x,_) = x
val getThree : (bool * bool * bool) -> bool let getThree (x,_,_) = x
assert headB : getTwo b
assert headC : getThree c
assert a1 : tag one
assert b2 : tag two
assert a3 : tag a
assert b4 : tag b
assert a5 : tag c
val z : bool * (bool * bool) let z = kept.[0]
assert b6 : tag z
assert a7 : tag bind
assert direct : tag kept.[0]
assert sliced : tag (xs.[1 .. 2]).[0]
assert localKey : let kept = xs in tag kept.[1]
"

private def run (t : Surface.Target) (s : String) : Elaboration.Check (List Bool) :=
  (Standard.linkSources t [("provider.lem", src)]).bind fun d =>
    (Standard.linkAfter d [("client.lem", "open import Provider " ++ s)]).map
      fun b => b.development.claims.map Elaboration.Claim.run

private def conflict := [
  "val v : vector (bool * bool * bool) 1 let v = [|nested|]",
  "val v : vector (bool * (bool * bool)) 1 let v = [|flat|].[0 .. 1]",
  "val v : vector (bool * (bool * bool)) 0 let v = [|flat|].[1 .. 1]",
  "val v : bool * bool * bool let v = [|nested|].[0]",
  "val v : bool * (bool * bool) let v = front [|flat|]",
  "val v : vector (bool * bool * bool) 1 let v = keep [|nested|]",
  "val v : bool * bool * bool let v = pick [|nested|] nested",
  "val v : bool * (bool * bool) let v = choose [|flat|] flat",
  "let v = (keep [|nested|] : vector (bool * bool * bool) 1)",
  "let v = let x = [|flat|] in let x = [|nested|] in (x.[0] : bool * bool * bool)"]

private def isConflict {α} : Elaboration.Check α → Bool
  | .error d => d.message == "conflicting source tuple grouping"
  | .ok _ => false

/-- Duplicate declarations and a prefix from another family cannot authorize a key. -/
private def notes (t : Surface.Target) : Bool := Id.run do
  let .ok d := Standard.linkSources t [("provider.lem", src)] | return false
  let w := d.development.world
  let ns := Elaboration.publicNames d.development.exports
  let i := site d.prepared.classes d.prepared.qualifiedPart (w := w) d.development.files.extension.rules_eq
  let some q := i.table.lookup ["Provider", "choose"] | return false
  let path := fun x => (⟨⟨default, "Provider"⟩, [⟨default, x⟩]⟩ : Surface.Path)
  let bad := fun x => w.prepend (w.noteOf i.enabled (i.numeric.put (["Provider", x], q)))
  let view := fun w x => Elaboration.Shape.visibleFamily w ns [] (path x)
  return (view w "pick").isSome && (view w "front").isSome &&
    (view (bad "choose") "pick").isNone && (view (bad "front") "front").isNone

#guard [Surface.Target.hol, .isabelle].all fun t =>
  notes t &&
  (run t ok).toOption == some [false, true, true, false, true, false, true, false, true, false, true, true] &&
  conflict.all (fun c => isConflict (run t c)) &&
  !(run t "assert bad : tag [|flat|].[1]").isOk &&
  !(run t "assert bad : tag [|flat; nested|].[0]").isOk &&
  !(run t "assert bad : tag ([|nested|].[0] : bool * bool * bool)").isOk &&
  !(run t "val v : bool * bool * bool let v = [|flat|].[1]").isOk &&
  !(run t "val v : vector (bool * bool * bool) 1 let v = [|flat|].[1 .. 0]").isOk &&
  !(run t "val v : bool * bool * bool let v = pick [|flat|] nested").isOk

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained.ResultTests
