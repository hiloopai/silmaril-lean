module

public import Silmaril.X86.ABI.Bridge.Linux.Defs
public import Silmaril.X86.ABI.Linux.Contract.Thms

public section
namespace Silmaril.Proofs.X86.ABI.Bridge.Linux

open Silmaril.X86.ABI.Linux
open Silmaril.X86.ABI.Linux.Bridge
open Silmaril.X86.Registers

theorem unpack_injective (e : Entry) : Function.Injective (unpack e) := by
  intro x y h
  funext ⟨r, hr⟩
  cases r <;> try contradiction
  rename_i view
  cases view <;> try contradiction
  rename_i q
  have hm : q ∈ cells e := of_decide_eq_true hr
  rcases List.mem_cons.mp hm with rfl | hm
  · exact congrArg RawEntry.rax h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact congrArg (fun p : RawEntry => p.slots i) h

end Silmaril.Proofs.X86.ABI.Bridge.Linux
