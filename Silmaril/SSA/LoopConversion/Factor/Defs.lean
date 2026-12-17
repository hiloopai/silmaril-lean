module

public import Silmaril.SSA.LoopConversion.Labels.Defs

/-!
# Representation changes in threaded loops

Case (c) of Neel Krishnaswami's *ssa-v2*, `notes/concurrent/ghost.md`,
lines 315–331 at `40205948d21147ae5b2b42aff969102051e0c930`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace SSA.LoopConversion.Labels

open Nom SepAlg Designated.SC Designated.Ref
open scoped ProdAlg
variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

/-- Convert on feedback. Leave the exit alone. -/
noncomputable def edge (h : CTm T Γ ξ m' (.lab m)) : CTm T Γ ξ (.prod k m') (.lab (.prod k m)) :=
  .pair (.fst .stoup) (h.ssubst (.snd .stoup))

end SSA.LoopConversion.Labels
