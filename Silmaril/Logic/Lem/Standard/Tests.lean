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

end Silmaril.Logic.Lem.Standard.Tests
