module

import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Signature
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Signature
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Selector constraints across a typed import -/

namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

private def sources : Sources := [("schema.lem", "
  type cell 'a = <| item : 'a; flag : bool |>
  type sized ''w = <| bit : bool |>
  type chain 'a = <| sub : list (chain (list 'a)); values : list 'a |>
  ")]

private def path (name : String) : Surface.Path := ⟨⟨default, name⟩, []⟩

private def imported (name : String) : Surface.Path :=
  ⟨⟨default, "Client"⟩, [⟨default, "S"⟩, ⟨default, name⟩]⟩

private def selector (name : String) (a : Ty 1) : Scheme :=
  ⟨1, .arr (.named ⟨["Schema"], name, 1, 0⟩ anchor .param) a⟩

private def check (t : Surface.Target) : Check Bool :=
  (Standard.linkSources t sources).bind fun first =>
  (Standard.linkAfter first [("client.lem", "import Schema module S = Schema")]).map fun d =>
    let find := d.prepared.groups.fieldScheme? (publicNames d.development.exports)
    find (imported "item") == some (selector "cell" (.param 0)) &&
    find (imported "flag") == some (selector "cell" .bool) &&
    find (imported "values") == some (selector "chain" (.list (.param 0))) &&
    (find (path "item")).isNone && (find (imported "bit")).isNone && (find (imported "absent")).isNone

#guard [Surface.Target.hol, .isabelle].all fun t => (check t).toOption == some true

end Silmaril.Logic.Lem.Datatype.Adapter
