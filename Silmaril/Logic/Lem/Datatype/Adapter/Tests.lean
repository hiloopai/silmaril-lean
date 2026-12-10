module

import Silmaril.Logic.Lem.Datatype.Adapter.Defs
import Silmaril.Logic.Lem.Pattern.Coverage.Thms
meta import Silmaril.Logic.Lem.Datatype.Adapter.Defs
meta import Silmaril.Logic.Lem.Pattern.Coverage.Thms

/-! # Parsed files in the standard Lem linker and its designated runtime -/

namespace Silmaril.Logic.Lem.Datatype.Adapter.Tests
open Core Elaboration

private def evaluate (ss : Sources) : Check (List Bool) :=
  (Adapter.linkSources .hol TypeModel.unit ss).map fun d => d.2.development.claims.map (·.run)

private def base := ("base.lem", "
module M = struct
type bitpair 'a = bool * 'a
type cell 'a = <| seen : bool; item : 'a; subtree : tree 'a |>
and tree 'a = | Leaf | Fork of cell 'a * list (tree 'a * bool) | Values of bitpair 'a
val box : forall 'a. 'a -> cell 'a
let box x = <| item = x; subtree = Leaf; seen = false |>
let head = box true
end
")

private def src := ("main.lem", "
import Base
module Q = Base.M
open Q
type outer = <| inner : Q.cell bool |>
let a = <| inner = <| Q.head with seen = true; Q.subtree = Fork head [] |> |>
assert changed : a.inner.seen
assert retained : a.inner.Q.item
assert before : Q.head.seen
assert again : (<| a.inner with item = false |>).seen
assert local : let Q = a in Q.inner.item
")

#guard (evaluate [src, base]).toOption == some [true, true, false, true, true]

private def records := "type r 'a = <| tag : bool; value : 'a |>
  type s = <| label : bool |>
  let a = <| value = true; tag = false |> "

#guard (evaluate [("test.lem", records ++ "assert ok : a.value assert no : a.tag")]).toOption ==
  some [true, false]

private def sized := "
type pair ''n 'a = 'a * bool
type node 'a ''w = Stop | Push of pair ''w 'a * node 'a ''w
type env ''n 'a = <| payload : node 'a (''n + 1); valid : bool |>
type box = <| contents : env 4 bool |>
let b = <| contents = <| valid = true; payload = Push (true,false) Stop |> |>
assert ok : b.contents.valid"

#guard (evaluate [("test.lem", sized)]).toOption == some [true]

private def rejects (src msg : String) : Bool :=
  match evaluate [("test.lem", src)] with
  | .ok _ => false
  | .error err => err.message.contains msg

#guard rejects (records ++ "let b = <| value = true |>") "missing record field"
#guard rejects (records ++ "let b = <| value = true; tag = true; tag = false |>") "duplicate"
#guard rejects (records ++ "let b = <| a with tag = true; label = false |>") "foreign"
#guard rejects (records ++ "let b = <| a with label = false |>") "does not belong"
#guard rejects (records ++ "let b = <| a with tag = (true,true) |>") "mismatch"
#guard rejects (records ++ "let b = a.label") "does not belong"
#guard rejects (records ++ "let b = a.absent") "unknown record field"
#guard rejects (records ++ "let b = value") "unbound"
#guard rejects "let bad = <| x = true |> type r = <| x : bool |>" "unknown record field"
#guard rejects "type a = | A type b = | B val x : b let x = A" "mismatch"
#guard rejects "type t = Bad of t" "finite"
#guard rejects "type t = A of (t -> bool)" "unsupported recursive"
#guard rejects "type t = | Tag let Tag = true" "duplicate"
#guard rejects "type t ''w = | Tag let k = Tag" "expected type"
#guard rejects "type r ''w = <| b : bool |> let k = <| b = true |>" "expected type"
#guard rejects "type t = | A let rec f x = f x" "recursive"
#guard !(evaluate [base, ("other.lem", "type bad = Base.M.cell bool")]).isOk
#guard !(evaluate [base, ("other.lem", "import Base let x = <| seen = true |>")]).isOk

/-- Retain the checked base across linkAfter. Add the pattern primitives
through a component, then use the generated views at the final runtime. -/
private def patterns : Rules where
  target := .hol
  basis D := {frag := Pattern.Primitives.fragment, reference := @Pattern.Primitives.model D}

private def matchTree (total : Bool) (arms : List (Surface.Pattern × Surface.Expr))
    (P : Prepared) {fs : List Surface.File}
    (dev : DevelopmentWith ((P.rules .hol).union patterns rfl) P.types fs) :
    Check (Option Bool) := do
  let _ := dev.world.types
  let ns := publicNames dev.exports
  let hr := dev.files.extension.rules_eq
  let hd := dev.files.extension.types_eq
  let M := dev.world.runtime
  let a := Component.left (a := P.rules .hol) (b := patterns) (D := P.types) rfl
  let b := Component.right (a := P.rules .hol) (b := patterns) (D := dev.world.types) rfl
  let data := dev.world.dataIncludes hr rfl
  let views := P.views a dev.world hr hd
  let _ : @Pattern.Observations dev.world.types := views.observations
  let common : Pattern.Resolver M 0 := {data := data, primitives := b.includes hr rfl}
  let R : Pattern.Resolver M 0 := views.covered ns common
  let t : Ty 0 := .named ⟨["Main"], "outer", 0, 0⟩ Fin.elim0 Fin.elim0
  let v ← dev.exported ⟨⟨default,"Main"⟩, [⟨default,"a"⟩]⟩ t
  let body : Pattern.Resolver.Body dev.world.frag (.bool : Ty 0) := fun _ x =>
    match x.val with | .lit (.bool value) => .ok (.bool value) | _ => reject x.span "expected bool"
  let cs ← R.arms [] t .bool body arms
  if total && !Pattern.covered cs then reject default "insufficient pattern coverage"
  let result := Pattern.compile (l := []) data v.term (.bool false) cs
  return result.run M Fin.elim0 (fun i => i.elim0)

private def continuation (pat : String) (total := false) : Check (Option Bool) := do
  let row ← Surface.parseFile s!"let test x = match x with {pat} -> true end"
  let some ⟨_, .value (.plain _ body)⟩ := row.decls.head? | reject default "expected definition"
  let .cases _ arms := body.body.val | reject default "expected match"
  let fs ← parseSources [src, base]
  let [main, imported] := fs | reject default "expected two files"
  (prepare .hol .unit fs).bind fun P =>
    let r := (P.rules .hol).union patterns rfl
    let c := Component.left (a := P.rules .hol) (b := patterns) rfl
    let hooks := P.adapter .hol r c
    (linkFilesWith r P.types hooks [imported]).bind fun seed =>
      (linkAfter hooks seed [main]).bind (matchTree total arms P)

#guard (continuation "<| Main.inner = <| Main.Q.subtree = Main.Q.Fork <| Base.M.item = true |> [] |> |>").toOption == some (some true)
#guard (continuation "<| Main.inner = <| Main.Q.subtree = Base.M.Leaf |> |>").toOption == some none
#guard !(continuation "<| Main.inner = <| Main.Q.item = true; Base.M.item = true |> |>").isOk
#guard !(continuation "<| Main.inner = <| Main.subtree = Base.M.Leaf |> |>").isOk

private def alternatives :=
  "<| Main.inner = <| Main.Q.subtree = Base.M.Leaf |> |> -> false |
   <| Main.inner = <| Main.Q.subtree = Base.M.Values _ |> |> -> false |
   <| Main.inner = <| Main.Q.subtree = Base.M.Fork _ (_ :: _) |> |> -> false |
   <| Main.inner = <| Main.Q.subtree = Base.M.Fork <| Main.Q.item = false |> [] |> |>"

#guard !(continuation alternatives true).isOk
#guard (continuation (alternatives ++
  " -> false | <| Main.inner = <| Main.Q.subtree = Base.M.Fork <| Main.Q.item = true |> [] |> |>") true
  ).toOption == some (some true)

-- A continuation cannot reuse a familiar nominal key with new fields
-- or silently replace an abbreviation with a different expansion.
private def reused (before after : String) : Bool :=
  let one := fun s => parseSources [("same.lem", s)]
  match one before, one after with
  | .ok fs, .ok changed => match prepare .hol .unit fs with
    | .ok P => (linkFilesWith _ P.types (P.adapter .hol).hooks changed).isOk
    | .error _ => false
  | _, _ => false

#guard reused "type a = bool" "type a = bool"
#guard !(reused "type a = bool" "type a = nat")
#guard !(reused "type r = <| f : bool |>" "type r = <| f : nat |>")
#guard !(reused "type a = | Tag" "type a = | Other")

private def mixedFamily : Bool := Id.run do
  let .ok ⟨P, file⟩ := Adapter.linkSources .hol .unit [("test.lem", sized)] | return false
  let dev := file.development
  let ns := publicNames dev.exports
  let e := dev.files.extension
  let inc := dev.world.includes e.rules_eq e.types_eq
  let name := {root := ⟨default, "Test"⟩, rest := [⟨default, "Push"⟩] : Surface.Path}
  let some f := P.family? ns inc name | return false
  let node : Ty 1 := .named ⟨["Test"], "node", 1, 1⟩ (fun _ => 5) Ty.param
  let expected : Scheme := ⟨1, .arr (.prod (.param 0) .bool) (.arr node node)⟩
  return f.lengths == 1 && f.scheme.specialize? (fun _ => 5) == some expected &&
    (P.family? ns inc {name with root := ⟨default, "Missing"⟩}).isNone

#guard mixedFamily

end Silmaril.Logic.Lem.Datatype.Adapter.Tests
