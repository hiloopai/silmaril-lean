module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelow.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/TotClLaws.lean
   Revision 591017e03a909f2d0ec8b767a7da46ed71f07c9d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {l : S.LTy}

/-- Hereditary safety of a calculus part at a specified ceiling and lockset. -/
def _root_.SSA.SC.SafePTCl (Post : PostL T l) (D : Finset 𝔸) (c : T.Tr (I.lab l))
    (q : LPart 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ) : Prop :=
  SSA.SC.Pool.TotCl I.Mt T.sem T.lvl (fun O' _ => postPT Post q.2 O O') (fun _ _ => ∅) D c q.1 m O

end SSA.Designated.Ref
