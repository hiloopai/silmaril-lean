module

import Silmaril.Logic.Lem.Library.Collections.Unavailable.Thms
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Library.Collections.Unavailable.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Checked, uncallable declarations in a Standard file chain -/

namespace Silmaril.Logic.Lem.Library.Collections.Unavailable
open Elaboration

-- Declarations from the pinned library (NOTICES/Lem/LICENSE).
private def header : Sources := [("basic_classes.lem", "type ordering = LT | EQ | GT")]

private def emptyBy := "val emptyBy : forall 'a. ('a -> 'a -> ordering) -> set 'a"

private def sources (spec : String) : Sources := header ++ [
  ("set.lem", "open import Basic_classes " ++ spec ++ "
      declare ocaml target_rep function emptyBy = `Pset.empty`"),
  ("map.lem", "open import Basic_classes Set
      type map 'k 'v
      val emptyBy : forall 'k 'v. ('k -> 'k -> ordering) -> map 'k 'v"),
  ("relation.lem", "open import Basic_classes Set
      type rel_set 'a 'b = set ('a * 'b)
      type rel 'a 'b = rel_set 'a 'b
      val transitiveClosureByEq : forall 'a. ('a -> 'a -> bool) -> rel 'a 'a -> rel 'a 'a
      val transitiveClosureByCmp : forall 'a. ('a * 'a -> 'a * 'a -> ordering) -> rel 'a 'a -> rel 'a 'a")]

private def run (t : Surface.Target) (ss : Sources) : Check Bool := do
  let fs ← parseSources ss
  (Standard.prepare t fs).bind fun p =>
    let a := (adapter t p.types p.collections).combine p.adapter rfl
    (linkFilesWith _ _ a.hooks fs).map fun b =>
      let ns := publicNames b.exports
      b.separated && [Op.emptyBy, .mapEmptyBy, .closureByEq, .closureByCmp].all fun o =>
        let k := o.slot.key
        b.world.vacant k && ((ns.resolve default k).toOption.map Subtype.val == some k) &&
          decide (ns.unavailable k = some o.slot.profile.plain) && b.files.jobs.any fun
            | .install s ⟨_, .spec x none _⟩ pub =>
              s.key x.val == k && pub.unavailable.isSome && !pub.awaitUndefined
            | _ => false

#guard [Surface.Target.hol, .isabelle].all fun t => (run t (sources emptyBy)).toOption == some true
#guard !(run .isabelle (sources emptyBy ++ [("client.lem", "open import Set let f = Set.emptyBy")])).isOk
#guard !(run .hol (sources (emptyBy.replace "ordering" "bool"))).isOk
#guard !(run .hol (sources (emptyBy.replace "emptyBy" "emptyBy [`alias`]"))).isOk
#guard !(run .hol (sources (emptyBy ++ " " ++ emptyBy))).isOk
#guard !(run .hol (sources (emptyBy ++ " let emptyBy = true"))).isOk
-- An unavailable spelling shadows a callable import of the same name.
private def shadow (body : String) :=
  sources ("open import Other " ++ emptyBy ++ body) ++ [("other.lem", "let emptyBy = true")]

#guard (run .hol (shadow " let f = Other.emptyBy")).toOption == some true
#guard !(run .hol (shadow " let f = emptyBy")).isOk
#guard !eligible .coq .emptyBy
#guard !eligible .ocaml .closureByCmp

end Silmaril.Logic.Lem.Library.Collections.Unavailable
