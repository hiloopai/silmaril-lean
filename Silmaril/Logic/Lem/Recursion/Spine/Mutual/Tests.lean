module
import all Silmaril.Logic.Lem.Reconstruction.Whole.Standard
meta import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
import all Silmaril.Logic.Lem.Recursion.Spine.Mutual.Examples
meta import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Examples
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Read
import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Client
meta import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Read
meta import Lean.Util.CollectAxioms

/-! # Interleaved curried clauses and a polymorphic fold at a middle argument -/

namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual.Tests
open Elaboration Examples
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false

private def sample (fs : List Surface.File) (t : Surface.Target) : Check (List Nat × List Bool) :=
  (Standard.prepare t fs).bind fun p =>
    let h := (adapter p).hooks
    let i := Component.right (a := rules t) (b := p.rules) (D := p.types) rfl
    let metadata := Reconstruction.Whole.Bundle.librarySites p i
    let R := ((Written.bundle p).union metadata).readerWith p i 96 h
    (linkFilesWith _ _ h fs).bind fun b => do
      unless (R.readBuild? b rfl rfl).isSome do reject default "incomplete certificate"
      let jobs := (CrossTarget.Scheduled.sites b.files).map fun z => (Reconstruction.Whole.operands z.decl.val).length
      return (jobs, b.claims.map Claim.run)

theorem flips (isa : Bool) : sample peers.val (Examples.target isa) = .ok ([4], [true, true, true]) := by
  cases isa <;> lem_rfl

theorem reduces (isa : Bool) : sample fold.val (Examples.target isa) = .ok ([2], [false, true]) := by
  cases isa <;> lem_rfl

theorem toggles (isa : Bool) : sample plain.val (Examples.target isa) = .ok ([2], [true]) := by
  cases isa <;> lem_rfl

private def replace (ss : Sources) (old new : String) : Sources :=
  ss.map fun (path, src) => (path, src.replace old new)

private def answers (ss : Sources) (counts : List Nat) (xs : List Bool) :=
  [Surface.Target.hol, .isabelle].all fun t =>
    ((parseSources ss).bind (sample · t)).toOption == some (counts, xs)

private def change := replace (texts peers)
private def signedL := "val left : forall 'a. bool -> list 'a -> bool"
private def signedR := "val right : forall 'a. list 'a -> bool -> bool"

#guard answers (change (signedL ++ "\n" ++ signedR) "") [4] [true, true, true]
#guard [signedL, signedR].all fun s =>
  let mono := replace (replace (change s "") "forall 'a. " "") "list 'a" "list bool"
  answers (replace mono "[[false]; [true]; []]" "[false; true; false]") [4] [true, true, true]

-- The list element and the accumulator occur in opposite orders in the two types.
#guard answers [("carry.lem", "let rec keep v [] = v
and skip [] w = w
and keep v (x :: xs) = skip xs v
and skip (x :: xs) w = keep w xs
assert value : keep true [[true]]
assert other : skip [false] false")] [4] [true, false]
#guard answers (replace (texts fold) "val reduce : forall 'a 'b. ('a -> 'b -> 'a) -> list 'b -> 'a -> 'a" "")
  [2] [false, true]
#guard answers (change "if b then false else true" "if b then true else false") [4] [false, false, true]
#guard answers (change "left k tl" "(fun a -> left a tl) k") [4] [true, true, true]
#guard ["automatic", "manual"].all fun mode =>
  answers (change "left k tl" ("left k tl\ndeclare termination_argument left = " ++ mode)) [4, 0] [true, true, true]

-- An ordinary unary group and a joined fold retain their previous readers.
#guard answers ([("previous.lem", "val isEmpty : list bool -> bool
let rec isEmpty [] = true and isEmpty (x :: xs) = false
val found : bool -> list bool -> bool
let rec found b [] = false and found b (x :: xs) = if x then b else found b xs
assert hit : found true [false; true]")] ++ texts peers) [2, 2, 4] [true, true, true, true]

/-- Test failures at installation, after syntax and preparation have
succeeded. Remove the client so a broken call there cannot mask admission. -/
private def rejects (old new : String) (reason : String := "") : Bool :=
  [Surface.Target.hol, .isabelle].all fun t => Id.run do
    let .ok fs := parseSources (change old new).dropLast | return false
    let .ok p := Standard.prepare t fs | return false
    match linkFilesWith _ _ (adapter p).hooks fs with
    | .ok _ => return false
    | .error e => return reason.isEmpty || e.message.contains reason

#guard rejects "left k tl" "left k [x]" "matched tail"
#guard rejects "left k tl" "if k then left k tl else left k [x]" "matched tail"
#guard rejects "right (x :: tl) k" "right (x :: tl) (k : list bool)"
#guard rejects "left k tl" "left k [x]\ndeclare termination_argument left = automatic" "matched tail"
#guard rejects "left b [] = b" "left b [] = right [] b" "empty clause"
#guard rejects "left k tl" "(fun h -> h k tl) left" "matched tail"
#guard rejects "left k tl" "(fun tl -> left k tl) [x]" "matched tail"
#guard rejects "right (x :: tl) k" "right (x :: tl) tl"
#guard rejects "right (x :: tl) k" "right (left :: tl) k"
#guard rejects "and left b [] = b" ""
#guard rejects "and left b [] = b" "and left b [] = b and left b [] = true"
#guard rejects "left b []" "left b (a :: ys)"
#guard rejects signedL ""
#guard rejects signedR ""
#guard rejects signedR "val right : forall 'a. list 'a -> list bool -> bool"
#guard rejects "Flags.turn r" "Flags.missing r"

run_elab do
  for n in [``Guard.check, ``Branches.smaller_eq, ``Branches.equations_iff, ``Origin.row_eq,
      ``Origin.unique, ``Origin.targets_iff, ``Origin.named, ``Origin.installed, ``Origin.portable,
      ``Pair.first_eq, ``Origin.base_eq, ``Origin.step_eq, ``Origin.later, ``Origin.assignment_iff, ``adapter,
      ``Written.Reading.operand, ``Written.Reading.describes, ``Written.authorized, ``Written.ready,
      ``Written.bundle, ``flips, ``reduces, ``toggles, ``Examples.foldl, ``Examples.Client.targets] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Recursion.Spine.Mutual.Tests
