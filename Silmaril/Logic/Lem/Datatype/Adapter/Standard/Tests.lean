module

import Silmaril.Logic.Lem.Datatype.Adapter.Standard.Thms
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Datatype.Adapter.Observation.Defs

/-! # Linked record assertions with field equations in the final world -/

namespace Silmaril.Logic.Lem.Datatype.Adapter
open Elaboration

private def selection (ns : Namespace) : (e : Surface.ExprNode) → Option (PLift (Selection ns [] e))
  | .field .. => some ⟨.field⟩
  | .ident p => do
    let ⟨(q, r), h⟩ ← findPrefix (valuePrefix ns []) ⟨p.root, []⟩ p.rest
    return ⟨.path (q := q) (r := r) h⟩
  | _ => none

/-- Reject any assertion outside the theorem's domain. A successful
observation retains the theorem for the claim whose run value is returned. -/
private def observe {t ss} (d : Standard.Linked t ss) (c : Claim d.development.world) :
    Option {b : Bool // b = c.run ∧
      FieldValue (ps := []) (ls := []) d.prepared.groups d.development.world c.scope c.source.val c.term} := do
  let h ← selection c.scope c.source.val
  return ⟨c.run, rfl, standardSelection d c h.down⟩

private def types : Sources := [("headers.lem", "
  type lanes ''w 'a = vector 'a (''w + 1)
  type packet 'a ''n = <| data : lanes ''n 'a; seen : bool |>
  type box = <| body : packet bool 1 |>
  let initial = <| body = <| seen = false; data = [|true;false|] |> |>
  assert first : initial.body.seen")]

private def use := "
  import Headers
  module M = Headers
  open M
  let now = <| M.initial.body with M.seen = true |>
  let flipped = <| now with data = [|false;true|] |>
  assert old : M.initial.M.body.M.seen
  assert changed : now.seen
  assert kept : flipped.M.seen
  assert payload : (<| flipped with seen = flipped.data.[1] |>).seen
  assert original : (<| now with seen = now.data.[1] |>).seen"

private def run (t : Surface.Target) (resume : Bool) : Option (List Bool) := do
  let client := [("use.lem", use)]
  let values {ss} (d : Standard.Linked t ss) :=
    d.development.claims.mapM fun c => (observe d c).map Subtype.val
  if resume then
    (Standard.linkSources t types).toOption.bind fun start =>
      (Standard.linkAfter start client).toOption.bind values
  else
    (Standard.linkSources t (client ++ types)).toOption.bind values

#guard [Surface.Target.hol, .isabelle].all fun t =>
  [false, true].all fun resume => run t resume == some [false, false, true, true, true, false]

private def rejects (suffix msg : String) : Bool :=
  match Standard.linkSources .hol (types ++ [("use.lem", use ++ " " ++ suffix)]) with
  | .ok _ => false
  | .error e => e.span.start.file == "use.lem" && e.message.contains msg

#guard rejects "let bad = <| now with M.seen = true; seen = false |>" "duplicate"
#guard rejects "let bad = <| now with data = [|true|] |>" "type mismatch"
#guard rejects "let bad = now.body" "does not belong"

end Silmaril.Logic.Lem.Datatype.Adapter
