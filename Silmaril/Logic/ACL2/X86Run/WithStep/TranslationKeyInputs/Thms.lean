module

public import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder.Thms
public import Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs

open Standard Object Status

theorem rflags_equation (state : Object) :
    rflags state = eval Source.rflagsFormals Source.rflags (by decide) (fun _ => state) := rfl

theorem rflagsA_equation (state : Object) :
    rflags state = eval Source.rflagsAFormals Source.rflagsA (by decide) (fun _ => state) := rfl

theorem rflags_of_rejected (state : Object) (h : recordP AppView.primitives state = false) :
    rflags state = integer 2 :=
  AppView.persistentRead_of_not_recordP rflagsField nil state h

theorem rflagsFix_equation (value : Object) :
    loghead (integer 32) value =
      eval Source.rflagsFixFormals Source.rflagsFix (by decide) (fun _ => value) := rfl

theorem acBit_equation (value : Object) :
    acBit value = eval Source.acBitFormals Source.acBit (by decide) (fun _ => value) := rfl

theorem nxeBit_equation (value : Object) :
    nxeBit value = eval Source.nxeBitFormals Source.nxeBit (by decide) (fun _ => value) := rfl

theorem address_equation (linear : Object) :
    fixAddress linear = eval Source.addressFormals Source.address (by decide) (fun _ => linear) := rfl

theorem efer_equation (state : Object) :
    efer state = eval Source.eferFormals Source.efer (by decide) (fun _ => state) := rfl

theorem ac_equation (state : Object) :
    acBit (rflags state) = eval Source.acFormals Source.ac (by decide) (fun _ => state) := rfl

theorem nxe_equation (value : Object) :
    nxeBit value = eval Source.nxeFormals Source.nxe (by decide) (fun _ => value) := rfl

theorem vpn_equation (localAddress : Object) :
    vpn localAddress = eval Source.vpnFormals Source.vpn (by decide) (fun _ => localAddress) := rfl

attribute [local irreducible] rflags OperationMode.msr Rip.logext CacheKeyBinder.eval

/-- Consume the three derived key fields and the normalized address in the checked binder. -/
theorem select_equation (linear : Object) (remaining : Fin 6 → Object) (state miss : Object) :
    selectResult linear remaining state miss = eval Source.selectFormals Source.select (by decide)
      ![linear, remaining 0, remaining 1, remaining 2, remaining 3, remaining 4, remaining 5,
        state, miss] := by
  rw [selectResult, CacheKeyBinder.select_equation]
  rfl

end Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs
