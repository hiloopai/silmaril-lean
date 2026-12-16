module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Sound.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.Sound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Sound.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- Theory 6.2 (a) and (d). -/
theorem DerD16.sound {Sg : SpecsD16 I} {𝓔 : EffAlgD16 I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 I Γ l) (r r' : RTmD16 I Γ l .reg) (P : AssnD16 I Γ),
      Sg.ax L r r' P → EqRegD16 L r r' P)
    {j : JudgD16 I 𝓔} (h : DerD16 Sg 𝓔 j) : j.Valid :=
  DerD16.proof_sound hE hI hW1 hW2 hSg hAx h

end Ref

end SSA
