module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Indreln.Source.Separate.Standard
import Silmaril.Logic.Lem.Indreln.Source.Separate.Thms
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
meta import Silmaril.Logic.Lem.Indreln.Source.Separate.Standard
meta import Silmaril.Logic.Lem.Standard.Thms

namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Tests
open Elaboration
open scoped Shallow

-- Separate sites with an intervening reference to the earlier constructor.
private def small := lem_files% ["a.lem" => "
  let ok = true
  indreln [P : bool -> bool -> bool witness type W; check pc;]
  p : forall x. ok ==> P true x
  let retained = p_witness true
  module Later = struct let ok = false end
  open Later
  indreln [Q : list bool -> bool witness type V; check qc;]
  nil : forall. true ==> Q []
  and lhs : forall x. Q [] && P true x ==> Q [x]
  and rhs : forall x. P true x && Q [] ==> Q [x]
  let a = lhs_witness true nil_witness retained
  let b = rhs_witness false (p_witness false) nil_witness
  let badLeft = lhs_witness true a retained
  let badRight = rhs_witness false retained nil_witness
  let answers = [qc a; qc b; qc badLeft; qc badRight]"]

private def smallFields (r : Surface.Rule) : Option Surface.Ty :=
  let b : Surface.Ty := ⟨default, .app ⟨⟨default, "bool"⟩, []⟩ []⟩
  some (r.binders.foldr (fun _ t => ⟨default, .arrow b t⟩) b)

private def read (t : Surface.Target) (profile : Standard.Profile t)
    (fs seed : List Surface.File) : Check (List (Option (List Bool))) :=
  (Separate.prepare t seed ["A"] smallFields profile).bind fun p =>
  let adapter := Separate.extend p.codec p.supply.predicates smallFields p.standard.adapter
  (linkFilesWith _ _ adapter.hooks fs).bind fun d => do
    let a := Core.Ty.list .bool (n := 0)
    let some v := Separate.symbol? d.world.frame ["A", "answers"] (.list (Adapter.maybeTy a))
      | reject default "missing answers"
    let xs := d.world.runtimeAt d.files.extension.types_eq _ v.val Fin.elim0
    return List.map (p.codec.results.maybeAt Fin.elim0 a).symm xs

-- Kernel conversion checks the source and both installations through
-- the lookup of the final binding. Execute the four values separately.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
example : (read .hol {predicates? := some Standard.fullPredicates} small.val small.val).isOk := by
  decide +kernel

private def run (t : Surface.Target) (src proposed : String) : Check (List (Option (List Bool))) := do
  let f ← Surface.parseFileNamed "a.lem" src
  let seed ← Surface.parseFileNamed "a.lem" proposed
  read t (Lem.Tests.Standard.mathematical t) [f] [seed]

private def original := (small.val.head?.map (·.source)).getD ""

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t original original).toOption == some [some [true], some [false], none, none]

-- A qualified exposure or an alias outside the syntactic name ban
-- must prevent removal of the canonical key restriction.
private def key := ["A", "P"]
private def exposed := Namespace.mk ["A"] [("P", key)] []

example : covered [key] 2 exposed ["P"] = true := by decide +kernel
example : covered [key] 2 (.mk [] [("alias", key)] []) ["P"] = false := by decide +kernel
example : covered [key] 2 (.mk [] [] [("A", exposed)]) ["P"] = false := by decide +kernel

private def malformed := [
  ("let ok = false", "let ok = false let P x y = x"),
  ("let ok = false", "let ok = false let pc = pc"),
  ("let ok = false", "let ok = false type W = | Wrong"),
  ("true nil_witness retained", "true retained nil_witness"),
  ("true nil_witness retained", "true nil_witness"),
  ("ok ==> P", "Q [] ==> P"),
  ("ok ==> P", "ok ==> Q"),
  ("P true x &&", "P (P true x) x &&"),
  ("rhs : forall x.", "rhs : forall P."),
  ("check pc;", "check qc;"),
  ("witness type V", "witness type W")]

private def forged := [
  ("Q [] && P true x", "P true x && Q []"),
  ("P true x && Q []", "Q []"),
  ("check pc;", "check forged;"),
  ("nil : forall. true ==> Q []", "nil : forall. true ==> Q [] and extra : forall. true ==> Q []")]

#guard malformed.all fun (a,b) =>
  let s := original.replace a b
  !(run .hol s s).isOk

#guard forged.all fun (a,b) => !(run .hol original (original.replace a b)).isOk

end Silmaril.Logic.Lem.Indreln.Source.Separate.Tests
