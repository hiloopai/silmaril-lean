module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.AndElim.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.AndElim.Defs

open Silmaril.Logic.Smt
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.AndElim

private def xs : List SE := [.atom "left", .atom "right"]
private def p : LinkedPacket :=
  ⟨⟨[], [.fixed (conjunction xs)], .atom "tracker"⟩,
    #[⟨boolSort, .atom "l", [], 1, .atom "left"⟩, ⟨boolSort, .atom "r", [], 1, .atom "right"⟩,
      ⟨boolSort, andKey, [0, 1], 3, conjunction xs⟩], [2], 0⟩
private def a : Asserted.Projection := ⟨5, [⟨4, 2, .slot 0⟩]⟩

#guard (link p a ⟨3, 4, 2, 1, 1⟩).isSome
#guard !(link p a ⟨3, 2, 2, 1, 1⟩).isSome
#guard !(link p a ⟨3, 4, 2, 0, 1⟩).isSome
#guard !(link p a ⟨3, 4, 2, 1, 0⟩).isSome

-- Treating the parent as an unexamined Boolean would miss the false conjunct.
#guard !(eval (fun t => decide (t ≠ .atom "right")) (conjunction xs))
