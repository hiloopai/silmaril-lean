module

import Silmaril.Logic.Lem.Numeric.Class.Whole.Read
meta import Silmaril.Logic.Lem.Numeric.Class.Whole.Read
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Whole-source coverage of the length-class and ordinary numeric jobs in one link -/

namespace Silmaril.Logic.Lem.Numeric.Class.Whole.Tests
open scoped Shallow
open Reconstruction.Whole (BatchTree)
variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

private def files := lem_files% [
  "client.lem" => "open import Lib
module P = Lib
val run : forall ''w. P.Test ''w; ''w >= 1 => vector bool ''w -> bool
let run xs = if xs.[0] then P.copy xs else false
instance (P.Test 2)
let last xs = xs.[1]
let test xs = if P.helper (xs : vector bool 2) then xs.[0] else false
let extra xs = xs.[1]
end
let chosen = (run : vector bool 2 -> bool)
assert first : chosen [|true;false|]
assert second : P.last [|true;false|]",
  "lib.lem" => "class (Test ''n) val test : vector bool ''n -> bool
val last : vector bool ''n -> bool
val {hol} extra : vector bool ''n -> bool end
class (Other ''m) val helper : vector bool ''m -> bool end
instance (Other 2) let helper ys = ys.[0] end
let copy xs = test xs
val fst : forall ''n. ''n >= 1 => vector bool ''n -> bool
let fst xs = xs.[0]"]

private def plan := (Shallow.success (Standard.prepare t files.val)
  (by rcases ht with rfl | rfl <;> lem_rfl)).val

private def checked := files.link _ _ (standard (plan ht)).hooks (by rcases ht with rfl | rfl <;> lem_rfl)
private def reduced := files.link _ _ (Expressions.replay (plan ht)).val (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem reduced_eq : reduced ht = checked ht := by
  simp only [reduced, checked, (Expressions.replay (plan ht)).property]

private theorem count : (checked ht).development.files.jobs.length = 12 := by rcases ht with rfl | rfl <;> lem_rfl

private theorem allJobs :
    ∃ x : BatchTree (Expressions.profile (plan ht) (bundle (plan ht)).contract) (policy (plan ht)).target files.val
      (Reconstruction.eraseBuild (checked ht).development), x.Matches (Expressions.alignment (plan ht) (bundle (plan ht)).law) := by
  rw [← reduced_eq ht]
  exact (reader (plan ht)).covers _ rfl rfl (by rcases ht with rfl | rfl <;> lem_rfl)

-- Hold the installation and names fixed. Change just the two source
-- bodies, whose specialized types are identical.
private def swapped (d : Surface.Decl) : Option Surface.Decl :=
  match d.val with
  | .instanceDef flag q path arg (.plain ls l :: .plain rs r :: rest) =>
      some ⟨d.span, .instanceDef flag q path arg
        (.plain ls {l with body := r.body} :: .plain rs {r with body := l.body} :: rest)⟩
  | _ => none

private def slots (a : Standard.Prepared t) {fs} (b : Elaboration.DevelopmentWith (policy a) a.types fs) :=
  (CrossTarget.Scheduled.sites b.files).filterMap fun h => do
    let other ← swapped h.decl
    let hr := h.through.rules_eq.symm.trans b.files.extension.rules_eq
    let hd := h.through.types_eq.symm.trans b.files.extension.types_eq
    let read := fun d => Factory.table? a hr hd h.scope d h.pub 32 h.install.extension
    let some g := read h.decl | none
    return ((List.finRange _).map (fun i => (g.rows i).slot.val), (read other).isSome)

private theorem positions : slots (plan ht) (checked ht).development = [([1, 0, 2], false)] := by
  rw [← reduced_eq ht]; rcases ht with rfl | rfl <;> lem_rfl

#guard ((checked (.inl rfl)).development.claims.map Elaboration.Claim.run) == [true, false]
#guard ((checked (.inr rfl)).development.claims.map Elaboration.Claim.run) == [true, false]

-- Reparse each changed source through the same grammar and linker.
-- Require a linker rejection, never a parse or preparation error.
private def texts {ss} (_ : Shallow.Parsed ss) := ss

private def issue (t : Surface.Target) (before after : String) : Option String := do
  let ss := (texts files).map fun (f, s) => (f, s.replace before after)
  let fs ← (Elaboration.parseSources ss).toOption
  let .ok a := Standard.prepare t fs | none
  let .error e := Elaboration.linkFilesWith _ _ (standard a).hooks fs | none
  return e.message

-- Swapping the bodies in the source and linking a *new* factory
-- is well-typed, with the opposite observations.
private def freshSwap (t : Surface.Target) : Option (List Bool) := do
  let ss := (texts files).map fun (f, s) => (f, s.replace
    "let last xs = xs.[1]\nlet test xs = if P.helper (xs : vector bool 2) then xs.[0] else false"
    "let last xs = if P.helper (xs : vector bool 2) then xs.[0] else false\nlet test xs = xs.[1]")
  let fs ← (Elaboration.parseSources ss).toOption
  let .ok a := Standard.prepare t fs | none
  let .ok b := Elaboration.linkFilesWith _ _ (standard a).hooks fs | none
  guard ((reader a).files? b.files rfl rfl).isSome
  return b.claims.map Elaboration.Claim.run

private def controls (t : Surface.Target) : Bool :=
  let msg := some "numeric instance method is not in scope for this class"
  freshSwap t == some [false, true] &&
    issue t "open import Lib" "import Lib" == msg &&
    issue t "instance (P.Test" "let last x = x instance (P.Test" == msg &&
    issue t "let extra xs = xs.[1]" "let extra xs = xs.[2]" == some "index outside vector"

#guard controls .hol && controls .isabelle

run_cmd do
  for n in [``of_rule, ``authorized, ``install_iff, ``linked, ``contract_domain, ``impossible,
      ``unique_assignment, ``computes_iff, ``InstanceIn.resolves, ``Factory.original, ``Factory.Table.once,
      ``Factory.Table.selected, ``Factory.Row.lowers,
      ``Factory.Table.agrees, ``Factory.Table.bijective, ``Factory.Table.equation, ``Factory.Table.denotes,
      ``Expressions.licensed, ``Expressions.realizes, ``Expressions.targets,
      ``reduced_eq, ``count, ``allJobs, ``positions] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Numeric.Class.Whole.Tests
