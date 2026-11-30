module

public import Silmaril.Prelude.Godel.Defs

namespace Silmaril.Proofs.Prelude.Godel

open Silmaril.Godel (Codec)

public theorem canonical_decode_eq_some {α : Type*} {Code : Type*} [DecidableEq Code]
    (codec : Codec α Code) (c : Code) (a : α) :
    codec.canonical.decode? c = some a ↔ codec.encode a = c := by
  constructor
  · intro h
    obtain ⟨b, _, hb⟩ := Option.bind_eq_some_iff.mp h
    split at hb
    · cases Option.some.inj hb
      assumption
    · contradiction
  · rintro rfl
    exact codec.canonical.decode_encode a

end Silmaril.Proofs.Prelude.Godel
