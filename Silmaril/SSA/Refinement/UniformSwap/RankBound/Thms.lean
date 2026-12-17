module

public import Silmaril.SSA.Refinement.UniformSwap.RankBound.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankBound

/-!
# The exact ordinal condition on a pure square

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformSwap

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}
variable {M : LTyR T.parts Γ m} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')} {h : CTm T Γ ξ m' (.lab m)}

/-- The ordinal inequality is exactly absence of a single-body gap.
This syntactic-to-semantic bridge needs only purity of the map. -/
theorem noRankDrop_iff (pure : h.Pure) :
    NoRankDrop M (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') ↔
      ¬ BodyGap M t t' h :=
  Proofs.noRankDrop_iff pure

end SSA.Designated.Ref.UniformSwap
