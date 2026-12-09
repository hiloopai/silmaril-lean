module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted.Defs

open Silmaril.Logic.Smt
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted

private def p : LinkedPacket :=
  ⟨⟨[], [.fixed (.atom "assertion")], .atom "tracker"⟩,
    #[⟨boolSort, .atom "a", [], 1, .atom "assertion"⟩,
      ⟨boolSort, .atom "t", [], 1, .atom "tracker"⟩], [0], 1⟩

#guard checkLeaf p ⟨3, 0, .slot 0⟩
#guard checkLeaf p ⟨4, 1, .tracker⟩
-- Both replacements below point to a real Boolean term in the same packet.
#guard !(checkLeaf p ⟨3, 1, .slot 0⟩)
#guard !(checkLeaf p ⟨4, 0, .tracker⟩)
#guard !(checkLeaf p ⟨3, 0, .slot 1⟩)

private def sample := "(typed-or-asserted-v1 (proof-nodes 5)
  (asserted (node 3 asserted (premises) (conclusion 0) (slot 0))))"

#guard ((Asserted.decode sample.toUTF8).map (·.leaves.length)) == some 1
#guard (Asserted.decode (sample.replace "(premises)" "(premises 9)").toUTF8).isNone
#guard (Asserted.decode (sample.replace "3 asserted" "3 hypothesis").toUTF8).isNone