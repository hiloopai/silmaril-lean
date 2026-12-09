module

public import Silmaril.Machine.BPF.Demo.Defs
import Silmaril.Machine.BPF.Translation.Thms
import Silmaril.Machine.BPF.Safety.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.Demo
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Demo

theorem accepted :
    Classic.checkBytes .little source = some filter.toArray ∧
    Translation.compileBytes .little .big source = some target ∧
    ISA.Extended.fromBytes .big .linux618 (Translation.features filter) target = some program ∧
    Safety.checkBytes .big .linux618 (Translation.features filter) 32 target = true := by
  decide +kernel

theorem safe_and_agrees (packet : Array ISA.Byte) (fuel : Nat)
    (enough : Translation.budget filter.length ≤ fuel) :
    Safety.FaultFree program ∧
    ∃ h, Classic.eval filter.toArray (Translation.flat packet) = .halt h ∧
      result packet fuel = some (.exit (h.value.setWidth 64)) := by
  obtain ⟨_, wire, decode, checked⟩ := accepted
  obtain ⟨q, dec, _, _, safe⟩ := Safety.checkBytes_sound checked
  rw [decode] at dec
  cases Option.some.inj dec
  have compiled := Translation.compileBytes_commutes .little .big filter .linux618
  rw [← source, wire, Option.bind_some, decode] at compiled
  obtain ⟨h, src, dst⟩ := Translation.compile_correct compiled.symm (Translation.flat packet)
    (Translation.flat_profile filter packet) config Extended.noCalls { shared := () } fuel enough
  refine ⟨safe, h, src, ?_⟩
  simpa only [result, Extended.runBytes, config, decode] using dst

end Silmaril.Proofs.Machine.BPF.Demo
