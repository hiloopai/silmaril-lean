module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSoundness.Defs

/-! # Remaining generator obligations for canonical Brookes weak simulation -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization

open Parallel LetIter.ProofRelevant.Semantics LetParIter
open GeneratedSoundness (Related)

variable {ν : Type} [DecidableEq ν]

set_option backward.isDefEq.respectTransparency false in
/-- The native equation obligation for the generated-equivalence dispatcher. -/
structure Remainder (Γ : Ctx ν SCType) : Prop where
  native {n : Nat} {β : BoundCtx SCType n} {A : SCType}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      {a b : LetIter.LocallyNameless.Tm ν Instr n}
      (da : LetIter.LocallyNameless.Derivation Instr Γ β a A)
      (db : LetIter.LocallyNameless.Derivation Instr Γ β b A) :
      LetIter.ProofRelevant.LocallyNameless.TypedEquiv.Related (⊥ : Bool) Γ
        (nativeTyping da) (nativeTyping db) →
      Related Lowered.MutuallySimulates γ ρ (derivation da) (derivation db)

end Silmaril.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization
