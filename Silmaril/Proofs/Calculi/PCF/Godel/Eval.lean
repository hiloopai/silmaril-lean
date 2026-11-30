module

public import Silmaril.Calculi.PCF.Godel.Defs

namespace Silmaril.Proofs.Calculi.PCF.Godel

open Silmaril.Godel (Codec)
open Silmaril.Calculi.PCF Silmaril.Calculi.PCF.Godel

variable {Code : Type*} {p : Bool} {τ : Ty}

public theorem encodedEval_iff (codec : Codec (Closed p τ) Code) (t v : Closed p τ) :
    EncodedEval codec (codec.encode t) (codec.encode v) ↔ Eval t v := by
  simp [EncodedEval]

public theorem encodedHalts_iff (codec : Codec (Closed p τ) Code) (t : Closed p τ) :
    EncodedHalts codec (codec.encode t) ↔ ∃ v, Eval t v := by
  constructor
  · rintro ⟨_, t', v, ht, _, h⟩
    cases Option.some.inj ((codec.decode_encode t).symm.trans ht)
    exact ⟨v, h⟩
  · rintro ⟨v, h⟩
    exact ⟨codec.encode v, (encodedEval_iff codec t v).mpr h⟩

end Silmaril.Proofs.Calculi.PCF.Godel
