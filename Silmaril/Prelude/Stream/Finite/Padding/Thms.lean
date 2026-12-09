module

public import Silmaril.Prelude.Stream.Finite.Padding.Defs
import Silmaril.Proofs.Prelude.Stream.Finite.Padding

/-! # Padded byte round trips -/

@[expose] public section

namespace Silmaril.Streams.PaddedBytes

@[simp] theorem toFinite_ofFinite (s : FiniteValid) : (ofFinite s).toFinite = s := by
  exact FiniteValid.ext_prefix rfl (fun i _ =>
    congrArg (fun t : ByteAligned => t.val.bits.get i) (ByteAligned.ofBytes_toBytes s.padToBytes))

@[simp] theorem ofFinite_toFinite (p : PaddedBytes) : ofFinite p.toFinite = p :=
  Proofs.Prelude.Stream.Finite.ofFinite_toFinite p

/-- Canonical padded encodings preserve all finite bit streams, regardless of alignment. -/
def finiteEquiv : PaddedBytes ≃ FiniteValid :=
  ⟨toFinite, ofFinite, ofFinite_toFinite, toFinite_ofFinite⟩

end Silmaril.Streams.PaddedBytes
