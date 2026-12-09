module

public import Silmaril.Prelude.Stream.Finite.Padding.Defs

public section

namespace Silmaril.Proofs.Prelude.Stream.Finite

open Silmaril.Streams

theorem ofFinite_toFinite (p : PaddedBytes) : PaddedBytes.ofFinite p.toFinite = p := by
  have h : p.toFinite.padToBytes = ByteAligned.ofBytes p.bytes := by
    apply Subtype.ext
    exact FiniteValid.ext_prefix (congrArg (8 * ·) p.length_eq.symm) (fun _ _ => rfl)
  cases p
  simp_all [PaddedBytes.ofFinite, PaddedBytes.toFinite]

end Silmaril.Proofs.Prelude.Stream.Finite
