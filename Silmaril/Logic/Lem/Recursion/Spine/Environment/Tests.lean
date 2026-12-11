module

import Silmaril.Logic.Lem.Recursion.Spine.Environment.Input
import Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Read
meta import Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Read
meta import Silmaril.Logic.Lem.Recursion.Spine.Environment.Input

/-! # Original clauses, branch priority, arithmetic selection and lexical scope -/

namespace Silmaril.Logic.Lem.Recursion.Spine.Environment.Tests
open Elaboration

private def client := "open import Num Caml_typedef
let sample = [EB_tv; EB_l 7; EB_tv; EB_tv]
val result : list nat
let result = match shiftE 3 5 sample with
| [EB_l a; EB_l b; EB_l c; EB_l d] -> [num_tv sample; a; b; c; d]
| _ -> []
end"

private def replace (ss : Sources) (before after : String) : Sources :=
  ss.map fun (k, v) => (k, v.replace before after)

private def run (t : Surface.Target) (ss : Sources) : Check (List Nat) :=
  (Standard.linkSources t (ss ++ [("use.lem",client)])).bind fun p => do
    let b := p.development
    let R := Clauses.Written.bundle p.prepared (.refl _) p.prepared.hooks
    let counts := (CrossTarget.Scheduled.sites b.files).filterMap fun a =>
      if (R.install (a.through.rules_eq.symm.trans b.files.extension.rules_eq)
        (a.through.types_eq.symm.trans b.files.extension.types_eq) a.install).isSome then
        some (a.pub.values, (Reconstruction.Whole.operands a.decl.val).length)
      else none
    unless counts == [(["num_tv"],3), (["shiftE"],2)] do reject default "unread environment clause"
    let _ := b.world.types
    let v ← b.exported ⟨⟨default,"Use"⟩,[⟨default,"result"⟩]⟩ (.list .nat)
    return v.term.value b.world.runtime Fin.elim0

private def countSpec := "val num_tv : list environment_binding -> nat"
private def signed := replace (replace sources "let rec\nnum_tv" (countSpec ++ "\nlet rec\nnum_tv"))
  "let rec\nshiftE" "val shiftE : nat -> nat -> list environment_binding -> list environment_binding\nlet rec\nshiftE"

-- The nil case can be moved past the first cons. The two cons
-- patterns still compete on EB_tv and must keep their priority.
private def reorder := replace sources
  "num_tv [] = (0:nat)\nand\nnum_tv (EB_tv::E) = 1 + num_tv E"
  "num_tv (EB_tv::E) = 1 + num_tv E\nand\nnum_tv [] = (0:nat)"

private def left := replace sources "let (+) = natAdd" "let (+) x y = x"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  [sources, signed, reorder].all (fun ss => (run t ss).toOption == some [3,5,17,4,3]) &&
    (run t left).toOption == some [1,3,3,3,3]

private def invalid := [
  (countSpec, "val num_tv : list bool -> nat"),
  ("num_tv [] = (0:nat)", "num_tv [] = num_tv E"),
  ("num_tv (EB::E) = num_tv E", "different (EB::E) = num_tv E"),
  ("num_tv (EB::E) = num_tv E", "num_tv (EB::E) = num_tv (EB::E)"),
  ("num_tv (EB::E) = num_tv E", "num_tv (EB::E) = unknown"),
  ("num_tv (EB::E)", "num_tv (num_tv::E)"),
  ("num_tv (EB::E)", "num_tv (E::E)"),
  ("num_tv (EB::E)", "num_tv (EB::EB_tv)"),
  ("num_tv (EB::E)", "num_tv []"),
  ("shiftE m n (EB::E)", "shiftE n m (EB::E)"),
  ("shiftE m n (EB::E)", "shiftE m n (m::E)"),
  ("shiftE m n []", "shiftE m (n:bool) []")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  invalid.all fun (a,b) => !(Standard.linkSources t (replace signed a b)).isOk

end Silmaril.Logic.Lem.Recursion.Spine.Environment.Tests
