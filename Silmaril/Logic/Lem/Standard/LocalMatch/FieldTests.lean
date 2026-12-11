module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import all Init.Control.State
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Local functions using a projected function field -/

namespace Silmaril.Logic.Lem.Standard.LocalMatch.FieldTests
open Core Elaboration
open scoped Shallow

-- The initializer sees the record s. The continuation sees the function
-- s. Compare against the direct field application at every state and tag.
private def files := lem_files% [
  "types.lem" => "type state = <| events : bool -> bool |>
let apply f x = f x
let fold f x y = f x y",
  "seen.lem" => "open import Types
let seen s tag =
  let s k = apply (fun x -> x) (s.events k) in
  s tag
let pick s tag =
  let request = fold (fun k x -> if x then s.events k else s.events false) in
  request tag true
let reads s k = s.events k",
  "client.lem" => "open import Types Seen
val test : bool -> bool
let test x =
  let s = <| events = (fun tid -> if tid then x else false) |> in
  if seen s true then pick s true else pick s false
assert found : test true
assert empty : test false"]

private def ty : Scheme := ⟨0, .arr (Library.Scalar.atom ["Types"] "state") (.arr .bool .bool)⟩
private def hol := lem_standard% files .hol
private def isa := lem_standard% files .isabelle

example : (lem_export% hol.development ["Seen","seen"] ty).apply Fin.elim0 =
    (lem_export% hol.development ["Seen","reads"] ty).apply Fin.elim0 := by lem_rfl

example : (lem_export% isa.development ["Seen","seen"] ty).apply Fin.elim0 =
    (lem_export% isa.development ["Seen","reads"] ty).apply Fin.elim0 := by lem_rfl

example : (lem_export% hol.development ["Seen","pick"] ty).apply Fin.elim0 =
    (lem_export% hol.development ["Seen","reads"] ty).apply Fin.elim0 := by lem_rfl

example : (lem_export% isa.development ["Seen","pick"] ty).apply Fin.elim0 =
    (lem_export% isa.development ["Seen","reads"] ty).apply Fin.elim0 := by lem_rfl

private def inputs {ss} (_ : Shallow.Parsed ss) := ss

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let run := fun a b =>
    let changed := (inputs files).map fun (n, s) => (n, s.replace a b)
    (linkSources t changed).map (fun d => d.development.claims.map Claim.run)
  (run "s.events k" "(s).events k").toOption == some [true,false] &&
    (run "state = <| events : bool -> bool" "state 'a = <| events : bool -> 'a").toOption == some [true,false] &&
    ["s.absent k", "k.events k", "s.events [k]", "s.events unseen"].all fun bad =>
      !(run "(s.events k)" ("(" ++ bad ++ ")")).isOk

end Silmaril.Logic.Lem.Standard.LocalMatch.FieldTests
