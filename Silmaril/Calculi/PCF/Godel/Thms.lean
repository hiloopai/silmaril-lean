module

public import Silmaril.Calculi.PCF.Godel.Defs
import Silmaril.Proofs.Calculi.PCF.Godel.Roundtrip
import Silmaril.Proofs.Calculi.PCF.Godel.Eval

@[expose] public section

namespace Silmaril.Calculi.PCF.Godel

open Silmaril.Godel (Codec natBytes)
open TypedLambda (Ctx)

@[simp] theorem decodeTy_encode (τ : Ty) : decodeTy? (encodeTy τ) = some τ :=
  Proofs.Calculi.PCF.Godel.decodeTy_encode τ

@[simp] theorem decodeTerm_encode {p : Bool} {Γ : Ctx Base} {τ : Ty} (t : Term p Γ τ) :
    decodeTerm? p Γ τ (encodeTerm t) = some t :=
  Proofs.Calculi.PCF.Godel.decodeTerm_encode t

/-- Canonical natural codes for all PCF types. -/
def tyNat : Codec Ty Nat :=
  Codec.canonical ⟨encodeTy, decodeTy?, decodeTy_encode⟩

/-- Canonical natural codes for a fixed typing context, result type and language flag. -/
def termNat (p : Bool) (Γ : Ctx Base) (τ : Ty) : Codec (Term p Γ τ) Nat :=
  Codec.canonical ⟨encodeTerm, decodeTerm? p Γ τ, decodeTerm_encode⟩

/-- The byte representation of type codes. -/
def tyBytes : Codec Ty (List UInt8) := tyNat.comp natBytes

/-- The byte representation of term codes. -/
def termBytes (p : Bool) (Γ : Ctx Base) (τ : Ty) : Codec (Term p Γ τ) (List UInt8) :=
  (termNat p Γ τ).comp natBytes

variable {Code : Type*} {p : Bool} {τ : Ty}

/-- Encoding and decoding preserve and reflect PCF's big-step evaluation. -/
theorem encodedEval_iff (codec : Codec (Closed p τ) Code) (t v : Closed p τ) :
    EncodedEval codec (codec.encode t) (codec.encode v) ↔ Eval t v :=
  Proofs.Calculi.PCF.Godel.encodedEval_iff codec t v

/-- The encoded halting predicate agrees with existence of a PCF evaluation result. -/
theorem encodedHalts_iff (codec : Codec (Closed p τ) Code) (t : Closed p τ) :
    EncodedHalts codec (codec.encode t) ↔ ∃ v, Eval t v :=
  Proofs.Calculi.PCF.Godel.encodedHalts_iff codec t

end Silmaril.Calculi.PCF.Godel
