module

public import Silmaril.SSA.BaseStructure.Defs
import Silmaril.Proofs.SSA.BaseStructure.StepSound.Valid

/-! # Soundness of one base inference

Adapted from Neel Krishnaswami’s *ssa-v2*, `lean/SSA/Ref/Sound.lean`
at `80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
Use validity in place of the recursive premises of his induction on `Der`.
-/

public section

namespace SSA.BaseStructure
open Nom SepAlg Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- Extend semantic soundness to derivations interleaving new rules with the base rules. -/
theorem Step.sound {Sg : Specs I} {𝓔 : EffAlg I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {c : Rule} {j : Judg I 𝓔} (h : Step Sg 𝓔 Judg.Valid c j) : j.Valid :=
  Proofs.stepSound hE hI hW1 hW2 hSg hAx h

end SSA.BaseStructure
