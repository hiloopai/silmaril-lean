module

import Silmaril.Logic.Lem.Library.Collections.Client.Extrema
meta import Silmaril.Logic.Lem.Library.Collections.Client.Extrema

/-! # Private uses of Set.findMin and Set.findMax

Use the pinned class, datatype and foreign specifications from the
Collections fixture. The client cannot execute the extrema, but a
method for another target can refer to them with both prerequisites.
-/

namespace Silmaril.Logic.Lem.Classes.Adapter.PrivateTests
open Elaboration Library.Collections

private def sources {ss} (_ : Shallow.Parsed ss) := ss

private def wrapper := "
include import Set
declare ascii_rep function Set.findMin = `least`
"

private def client := "
open import Basic_classes Maybe
import Set Wrapper
class (Private 'a)
  val {coq} foo : set 'a -> maybe 'a
end
default_instance forall 'a. SetType 'a, Eq 'a => (Private 'a)
  let foo = Set.findMin
end
"

private def run (t : Surface.Target) (text : String) :=
  Standard.linkSources t (sources Client.Extrema.files ++ [("wrapper.lem", wrapper), ("private.lem", text)])

private def observed (t : Surface.Target) (text : String) : Bool :=
  match run t text with
  | .error _ => false
  | .ok d =>
    let b := d.development
    let ns := publicNames b.exports
    let ctx := (inventory (d.prepared.classes.readNotes (w := b.world) b.files.extension.rules_eq) ns).context
    letI := sameProfile
    b.separated && ((ns.resolve default ["Wrapper", "least"]).toOption.map Subtype.val == some Op.findMin.slot.key) &&
      [Op.findMin, .findMax].all fun o =>
        let k := o.slot.key
        let s := o.slot.profile.plain
        b.world.vacant k && (ctx.names b.world k).isNone && decide (ctx.privateSpec ns k s = some o.profile) &&
          (({ctx with typeOnly := []} : Context).privateSpec ns k s).isNone &&
          (({ctx with typeOnly := [(k, ⟨s, []⟩)]} : Context).privateSpec ns k s).isNone

-- A fully erased dictionary and a partially selected dictionary use
-- the same private rule. Apply a qualified name in a lambda as well.
private def mixed := (client.replace "val {coq}" "val test : 'a -> bool\n  val {coq}").replace
  "let foo = Set.findMin" "let test x = true\n  let foo s = Wrapper.least s"

private def calls := [client, mixed, client.replace "Set.findMin" "Wrapper.findMax",
  client.replace "Set.findMin" "Wrapper.least"]

private def shadow := "class (Eq 'a) val fake : 'a -> 'a -> bool end\nclass (Private"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  calls.all (observed t) &&
    observed t ((mixed.replace "class (Private" shadow).replace "SetType 'a, Eq 'a" "Basic_classes.Eq 'a, SetType 'a")

-- Omitting either prerequisite, changing the result type, shadowing
-- the original class or making the field executable must fail.
private def mutations := [
  ("SetType 'a, Eq 'a => ", ""), ("SetType 'a, Eq 'a", "Eq 'a"),
  ("SetType 'a, Eq 'a", "SetType 'a"), ("maybe 'a", "maybe bool"),
  ("class (Private", shadow),
  ("val {coq} foo", "val foo")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  calls.all fun body => mutations.all fun (old, new) =>
    let changed := body.replace old new
    changed != body && (Surface.parseFileNamed "private.lem" changed).isOk && !(run t changed).isOk

end Silmaril.Logic.Lem.Classes.Adapter.PrivateTests
