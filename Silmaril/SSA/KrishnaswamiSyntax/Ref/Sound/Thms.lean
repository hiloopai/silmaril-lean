module

public import Silmaril.SSA.KrishnaswamiSyntax.Ref.Sound.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Ref.Sound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Sound.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- Theory 6.2 (a) and (d). -/
theorem Der.sound {Sg : Specs I♭} {𝓔 : EffAlg I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I♭ Γ l) (r r' : RTm I♭ Γ l .reg) (P : Assn I♭ Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {j : Judg I 𝓔} (h : Der Sg 𝓔 j) : j.Valid :=
  Der.proof_sound hE hI hW1 hW2 hSg hAx h

end Ref

end SSA.Interpreted
