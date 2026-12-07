module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Extraction.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Extraction.Defs

namespace Silmaril.Tests.Cerberus.BmcReturnExtraction

open Silmaril.Cerberus.Bmc
open GenericExtraction
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Extraction
open Cat

private def view : ExecutionView :=
  { blocking := ⟨[], [], []⟩
    preexec := ⟨[], [], [], []⟩
    witness := ⟨[], [], []⟩
    derived := []
    ub := []
    raceFree := true }

private def report : Report 0 :=
  { checks := []
    ub := []
    outputs := []
    hb := fun _ _ => false }

#guard (join view report (.loadedInt (.specified 23))).isSome
#guard (join view report (.int 23)).isNone

example : join view report (.loadedInt (.specified 23)) ≠
    join view report (.loadedInt (.specified 31)) :=
  specified_return_ne view report

end Silmaril.Tests.Cerberus.BmcReturnExtraction
