module

public import Silmaril.Machine.VirtualAddress.Pointer.Typed
public import Silmaril.Machine.VirtualAddress.Pointer.Representation
public import Silmaril.Prelude.Pointer.Representation

/-! Reuse the original virtual pointer images in a typed C pointer. -/

public section
namespace Silmaril.Machine.VirtualAddress.Ptr

instance {w : Width} {p : Part} {e : Endpoints} {n : Bool} :
    AddressWord.LittleEndian (Ptr w p e n) :=
  ⟨rfl, fun x => ByteStruct.IntegerLE.bytes_eq x.raw⟩

end Silmaril.Machine.VirtualAddress.Ptr
