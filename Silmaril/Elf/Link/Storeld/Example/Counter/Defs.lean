module

public import Silmaril.Elf.Link.Storeld.Example.Counter.Binary.Defs
import Silmaril.Proofs.Elf.Link.Storeld.Example.Counter.Frame

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Example

open Silmaril.Elf.Link.Dyn.LibMod (LibModule KeepsR)
open Silmaril.Elf.Link.Dyn.Proc (PState)
open Silmaril.X86 (Word)

theorem counter_owns {k : Nat} (hk : k < 8) :
    counterImage.owns counterBase (counterAddr.toNat + k) :=
  Silmaril.Proofs.Elf.Link.Storeld.Example.Counter.owns hk

theorem counter_keeps_value {s t : PState} {n : Word}
    (keeps : KeepsR (counterImage.owns counterBase) s.m.memory t.m.memory)
    (value : counterValue s = some n) : counterValue t = some n :=
  Silmaril.Proofs.Elf.Link.Storeld.Example.Counter.keeps_value keeps value

def counterLibrary : LibModule where
  own _ := counterImage.owns counterBase
  Inv := counterInvariant
  local_ := fun _ _ keep _ _ ⟨n, h⟩ => ⟨⟨n, counter_keeps_value keep h⟩, rfl⟩
  fns := []

def counterComponent : Component counterImage counterBase :=
  ⟨counterLibrary, fun _ _ => Iff.rfl, fun _ => counterContract, fun _ _ => leafContract⟩

end Silmaril.Elf.Link.Storeld.Example
