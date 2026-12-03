module

public import Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead

open Standard Object Status

attribute [local irreducible] appView PeripheralClock.readByte ifix binaryAdd loghead ash binaryLogior

theorem read32_equation (address state : Object) :
    read32 address state = eval Source.read32Formals Source.read32 (by rfl) ![address, state] := rfl

attribute [local irreducible] read32

theorem read64_equation (address state : Object) :
    read64 address state = eval Source.read64Formals Source.read64 (by rfl) ![address, state] := rfl

end Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead
