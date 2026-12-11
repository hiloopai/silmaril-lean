module

import Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Nominal
import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Jobs
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Ordinary and nominal recursion in the same source file -/

namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Tests
open scoped Shallow
open Elaboration Nominal
set_option maxRecDepth 40000

def files := lem_files% ["mixed.lem" => "type tree = Tip of bool | Fork of tree
let rec walk (t:tree) : bool = match t with Tip b -> b | Fork x -> walk x end
val f : forall 'a. list 'a -> bool
let rec f l = match l with [] -> true | x :: xs -> f xs end
val even : list bool -> bool
val odd : list bool -> bool
let rec even [] = true
    and odd [] = false
    and even (x :: xs) = odd xs
    and odd (x :: xs) = even xs
assert ok : odd [f [walk (Fork (Tip true))]]"]

def run (t : Surface.Target) : Check (List Bool × List Bool) :=
  (Lem.Standard.prepare t files.val).bind fun p =>
  let hooks := (Predicate.extend p rfl (Collect.extend p rfl (Mutual.Written.adapter p))).hooks
  (linkFilesWith _ _ hooks files.val).bind fun dev =>
  let jobs := Source.Written.Curried.observe (pinned? (.nominal p)) dev.files rfl
  .ok (jobs.map Prod.snd, dev.claims.map Claim.run)

example : run .hol = .ok ([false, true, true], [true]) := by lem_rfl
example : run .isabelle = .ok ([false, true, true], [true]) := by lem_rfl

run_elab do
  for name in [``multiple, ``interpreted, ``Selector.nominal, ``pinned?] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Tests
