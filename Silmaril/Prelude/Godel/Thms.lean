module

public import Silmaril.Prelude.Godel.Defs
import Silmaril.Proofs.Prelude.Godel.Bytes
import Silmaril.Proofs.Prelude.Godel.Codec

@[expose] public section

namespace Silmaril.Godel

universe u v

theorem Codec.encode_injective {α : Type u} {Code : Type v} (codec : Codec α Code) :
    Function.Injective codec.encode := fun _ _ h =>
  Option.some.inj ((codec.decode_encode _).symm.trans ((congrArg codec.decode? h).trans
    (codec.decode_encode _)))

/-- The canonicalized decoder recognizes exactly the encoder graph. -/
@[simp] theorem Codec.canonical_decode_eq_some {α : Type u} {Code : Type v} [DecidableEq Code]
    (codec : Codec α Code) (c : Code) (a : α) :
    codec.canonical.decode? c = some a ↔ codec.encode a = c :=
  Proofs.Prelude.Godel.canonical_decode_eq_some codec c a

@[simp] theorem natFromBytes_natToBytes (n : Nat) : natFromBytes? (natToBytes n) = some n :=
  Proofs.Prelude.Godel.natFromBytes_natToBytes n

/-- The byte decoder accepts precisely the canonical digit strings. -/
theorem natFromBytes_eq_some_iff (bytes : List UInt8) (n : Nat) :
    natFromBytes? bytes = some n ↔ natToBytes n = bytes :=
  Proofs.Prelude.Godel.natFromBytes_eq_some_iff bytes n

/-- Natural codes serialized as canonical little-endian bytes. -/
def natBytes : Codec Nat (List UInt8) :=
  ⟨natToBytes, natFromBytes?, natFromBytes_natToBytes⟩

end Silmaril.Godel
