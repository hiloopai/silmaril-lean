module

import Silmaril.Machine.Abi.SystemV.Execution.Thms
import Silmaril.Machine.CBackend.Lir.Bag.Thms
import Silmaril.Machine.CBackend.Lir.Bag.Translation.Thms
import Silmaril.Machine.Lemon.Compilation.Validation.Thms
import Silmaril.Machine.Link.SysVBag.Thms
import Silmaril.Machine.Link.Total.Thms

open Silmaril.Machine.Link

#print axioms Total.Linked.compose
#print axioms SysVBag.abiLink_of_relocation
#print axioms SysVBag.Internalizes.imports
#print axioms SysVBag.Spec.Total.invoke
#print axioms SysVBag.Spec.Admitted.loaded_of_writesWithin
#print axioms SysVBag.Canonical.Contract.of_refinement
#print axioms SysVBag.Compiles.sound
#print axioms SysVBag.compose_vs_link
#print axioms SysVBag.Spec.observations_agree
#print axioms Silmaril.Machine.Lir.Bag.MethodContract.mono
#print axioms Silmaril.Machine.Lir.Bag.MethodContract.transfer
#print axioms Silmaril.Machine.Lir.Bag.Run.internalize
#print axioms Silmaril.Machine.Lir.Bag.ofInventory_flatten
#print axioms Silmaril.Machine.Lemon.Native.Run.retires
#print axioms Silmaril.Machine.Lemon.Native.Run.final_unique
#print axioms Silmaril.Machine.Lemon.Compilation.Validation.sound
#print axioms Silmaril.Machine.Lemon.Compilation.AssemblyBag.Contract.toValidCompilation
