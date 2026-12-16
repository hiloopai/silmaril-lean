module

public import Silmaril.SSA.Refinement.UniformDer.Syntax.Defs

/-!
# An invariant indexed by a hidden ghost value

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.Ref.UniformReserve

open _root_.SSA.Ref
open Nom SepAlg UniformDer
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

/-- Split the source invariant by a ghost value. Each fiber refines `M`,
together they cover `M`, and the state map keeps names relative to
the ghost context. The body must preserve the *same* fiber. -/
structure Indexed {O : S.Ty} (M : LTyR T.parts Γ m) (h : CTm T Γ ξ m' (.lab m))
    (V : LTyR T.parts (O :: Γ) m) : Prop where
  within : SubD M.wk V
  cover : SubD V.ex M
  keeps : h.wkG.KeepsNames V

end SSA.Designated.Ref.UniformReserve
