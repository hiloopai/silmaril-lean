module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Source.Types.Check
import Silmaril.Logic.Lem.Datatype.Adapter.Standard.Thms
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Datatype.Adapter.Observation.Defs

/-! # Record equations and declaration-site tuple grouping through imports -/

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

namespace AliasKeys

-- "seg" is a triple whose middle component is itself a pair.
-- A client can shadow the type name but cannot change that shape.
private def producer := "
  type flat 'a = bool * 'a * bool
  type nest 'a = bool * ('a * bool)
  type seg = flat (bool * bool)
  type call = Leaf of (seg -> bool)
  type cell = <| item : seg; other : nest bool |>
  type lanes ''n 'a = bool * vector 'a ''n * bool
  type extra 'a ''m = lanes (''m + 1) 'a
  type packet = <| payload : extra bool 1 |>
  let start = <| item = (false,(false,true),false); other = (false,(true,false)) |>"

private def bridge := "import Base
  module A = Base
  include A
  type path = A.seg"

private def client := "open import Bridge
  type flat 'a = bool * ('a * bool)
  val readSeg : path -> bool
  let readSeg s = match s with (_,(_,q),_) -> q end
  let tree = A.Leaf readSeg
  let r = <| A.start with A.item = (true,(false,true),false) |>
  let v = <| payload = (false,[|true;false|],true) |>
  assert a : match tree with Leaf f -> f r.A.item end
  assert b : match r.other with (_,(y,_)) -> y end
  assert c : match v.payload with (_,_,b) -> b end"

private def unused : List String := [
  "val v : A.seg let v = (false,((true,false),true))",
  "let v = Leaf (fun s -> match s with (_,((_,b),_)) -> b end)",
  "let r = <| item = (true,((false,true),false)); other = (false,(true,false)) |>",
  "let r = <| start with other = (false,true,false) |>",
  "let v = <| payload = (false,([|true;false|],true)) |>"]

private def verified (t : Surface.Target) : Check Bool :=
  let files := [("base.lem", producer), ("bridge.lem", bridge)]
  let use := [("client.lem", client)]
  ((parseSources (use ++ files)).bind (Standard.prepare t ·)).bind fun p =>
  (p.start files).bind fun imports =>
  (Standard.linkAfter imports use).map fun d =>
  d.development.claims.map Claim.run == [true, true, true] && unused.all fun body =>
    let files := [("bad.lem", "open import Bridge\n" ++ body)]
    (parseSources files).isOk && match Standard.linkAfter imports files with
      | .error e => e.span.start.file == "bad.lem" && e.message.contains "grouping"
      | .ok _ => false

#guard [Surface.Target.hol, .isabelle].all fun t => (verified t).toOption == some true

open scoped Shallow
private def sources := lem_files% [
  "base.lem" => "type seg = bool * bool * bool",
  "use.lem" => "import Base module A = Base include A"]
private def linked := lem_standard% sources .hol
private def seg : TupleShape.Symbolic.Key (.prod .bool (.prod .bool .bool) : Numeric.Ty 0 0) :=
  ⟨TupleShape.Symbolic.tuple [.bool, .bool, .bool], by decide +kernel, rfl⟩
private def triple : Source.Entry := ⟨⟨[],[],[]⟩, _, some seg⟩

private theorem carried :
    (publicNames linked.development.exports).typeBindingAt ["Use","seg"] = some triple := by
  lem_rfl

private theorem exact_key (k) (h : triple.HasKey k) : k = seg :=
  h.unique (.inl rfl)

-- An ambiguous alias at the end exercises lookup across every earlier
-- assignment. Nested Fin.cases make this example exponential.
private def wide : String :=
  let names := (List.range 32).map fun i => "f" ++ toString i
  let fields := String.intercalate "; " (names.map (· ++ " : bool"))
  let values := String.intercalate "; " (names.map (· ++ " = true"))
  "type tri = bool * bool * bool\ntype r = <| " ++ fields ++ "; last : tri |>\n" ++
    "let x = <| " ++ values ++ "; last = (true,false,true) |>\n" ++
    "let y = <| x with last = (false,true,false) |>\n" ++
    "assert middle : match y.last with (_,b,_) -> b end"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ((Standard.linkSources t [("wide.lem", wide)]).toOption.map
    fun d => d.development.claims.map Claim.run) == some [true]

end AliasKeys

end Silmaril.Logic.Lem.Datatype.Adapter
