module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Complete Lem developments on the shared runtime -/

namespace Silmaril.Logic.Lem.Standard.Tests
open Elaboration (Check Sources Claim)

private def run (target : Surface.Target) (ss : Sources) : Check (List Bool) :=
  (linkSources target ss).map fun d => d.development.claims.map Claim.run

private def library : Sources := [
  ("string.lem", "val stringLength : string -> nat"),
  ("num.lem", "val natLess : nat -> nat -> bool"),
  ("sequence.lem", "
    let id x = x
    val all : list bool -> bool
    let rec all [] = true and all (x :: xs) = if x then all xs else false
    assert start : all []")]

private def client : Sources := [("check.lem", "
  open import Sequence String Num
  let longer x y = natLess (stringLength y) (stringLength x)
  val order : string * string -> bool
  let order (x,y) = id (longer x y)
  let yes = order (\"é\", \"a\")
  let no = order (\"a\", \"é\")
  assert present : exists (b IN {no; yes}). b
  assert every : all [yes; no]
  assert first : match [yes; no] with [] -> false | b :: _ -> b end")]

private def resume (t : Surface.Target) : Check (List Bool) :=
  (linkSources t library).bind fun d =>
    (linkAfter d client).map fun b => b.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t (client ++ library)).toOption == some [true, true, false, true] &&
    (resume t).toOption == some [true, true, false, true]

private def rejects (name src problem : String) : Bool :=
  let file := name ++ ".lem"
  match run .hol [(file, src)] with
  | .ok _ => false
  | .error e => (Surface.parseFileNamed file src).isOk &&
      e.span.start.file == file && e.message.contains problem

#guard rejects "string" "val stringLength : string -> bool" "no matching external"
#guard rejects "bool" "val not : bool -> bool let not x = x" "incorrect Bool"
#guard rejects "bad" "let x = if false then #'\\256' else #'a'" "outside byte"
#guard rejects "bad" "assert p : exists (b IN [true]). b" "IN"
#guard rejects "bad" "val f : list bool -> bool
  let rec f [] = true and f (x :: xs) = f [x]" "decrease"

private def types : Sources := [("types.lem", "
  type tag = | A | B of bool
  type row = <| name : string; flags : vector bool 2; label : tag |>
  let empty = <| label = A; flags = [|true;false|]; name = \"ok\" |>
  val wrap : bool -> tag
  let wrap b = B b")]

private def instances : Sources := [("instances.lem", "
  class (Test 'a) val accept : 'a -> bool end
  instance (Test bool) let accept x = x end
  val keep : forall 'a. Test 'a => 'a -> bool
  let keep x = accept x")]

private def relations : Sources := [("relations.lem", "
  indreln [P : bool -> bool -> bool witness type W; check chk;
    answers : input -> output -> list W; first : input -> output -> option]
    pos : forall x. x ==> P x x")]

private def rows : Sources := [("rows.lem", "
  open import Types Instances Relations
  let inline ident x = x
  declare hol target_rep function ident = `I`
  declare isabelle target_rep function ident = `id`
  let r = <| empty with label = B true |>
  val flag : tag -> bool
  let flag s = match s with A -> false | B b -> b end
  let (left, right) = (r.flags.[0], r.flags.[1])
  assert p : keep (ident (flag r.label))
  assert q : P left right
  assert s : exists (B x MEM [empty.label; r.label]). x
  assert t : match r.flags with [|x;y|] -> x end
  let v = pos_witness true
  let found = chk v
  let xs = answers true
  assert w : exists ((x, _) MEM xs). x")]

private def mixed := rows ++ instances ++ relations ++ types
private def stepwise (t : Surface.Target) : Check (List Bool) :=
  (Elaboration.parseSources mixed).bind fun fs => (prepare t fs).bind fun p =>
    (p.start instances).bind fun a => (linkAfter a types).bind fun b =>
      (linkAfter b relations).bind fun c => (linkAfter c rows).map fun d =>
        d.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t mixed).toOption == some [true, false, true, true, true] &&
    (stepwise t).toOption == some [true, false, true, true, true]

-- Adding a previously unknown carrier would change the interpretation of old terms.
#guard !((linkSources .hol instances).bind fun d => linkAfter d types).isOk

private def neg (rep : String) :=
  "val not : bool -> bool let not x = if x then false else true
   declare hol target_rep function not " ++ rep

#guard rejects "bool" (neg "x = x") "equation"
#guard rejects "bool" (neg "= `I`") "equation"
#guard rejects "bool" (neg "x = `~` bad") "backend"
#guard rejects "bool" (neg "x = `~` x declare hol target_rep function not x = x") "duplicate"
#guard match linkSources .hol [("bool.lem", neg "x = `~` x assert p : not false")] with
  | .error _ => false
  | .ok d => d.foreignSites.length == 1 && d.development.claims.map Claim.run == [true]

#guard rejects "bad" "type t = | A | B let i x = x assert p : i (match A with B -> true end)" "coverage"
#guard rejects "bad" "class (Test 'a) val accept : 'a -> bool end assert p : accept true" "dictionary"
#guard rejects "bad" "let i x = x assert p : i [|false|].[1]" "outside vector"
#guard rejects "bad" "indreln [P : nat -> bool] c : forall x. P x ==> P x" "decreasing"
#guard !(run .hol [("num.lem", "type int = | Forged")]).isOk

end Silmaril.Logic.Lem.Standard.Tests
