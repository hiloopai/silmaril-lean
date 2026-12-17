module

public import Silmaril.SSA.CASChoiceTyping.Defs
import Silmaril.Proofs.SSA.CASChoiceTyping.Primitive

/-! New Silmaril typings of the choice programs in Neel Krishnaswami's
*ssa-v2*, `notes/concurrent/ra/cas.md` §6. -/

@[expose] public section
namespace SSA.CASChoiceTyping
open CASChoice Designated.Ref Designated.RAV.Atomic RAV.Atomic
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]
noncomputable section

theorem specs_standard :
    specs (standard A) = aSpecs (iThr A) Counting.iapp Counting.iapp_smul := rfl

theorem effects_standard : effects (standard A) = aEff (iThr A) := rfl

/-- The built-in coin preserves the entire input assertion. -/
theorem primitive_der (P : Pure A) (Ax : CAx P.threads) (F : CAssn P.threads []) (φ : Fx) :
    Typed P Ax F φ (primitive P) :=
  Proofs.primitive_der P Ax F φ

/-- Same judgment for the numerical presentation in the released signature. -/
theorem pick_der (Ax : CAx (iThr A)) (F : CAssn (iThr A) []) (φ : Fx) :
    Typed (standard A) Ax F φ pick :=
  Proofs.pick_der Ax F φ

end
end SSA.CASChoiceTyping
