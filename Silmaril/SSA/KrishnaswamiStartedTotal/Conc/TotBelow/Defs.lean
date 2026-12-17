module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotBelow.Thms
public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelow.Thms

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Conc/TotBelow.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

@[expose] public section

namespace SSA.V5f8fd950.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {l : S.LTy}

/-- Test guarded hereditary total safety at every level and lockset allowed by the token. -/
def scTotCl (T : ThrModel I.toInterpretation 𝒩) : Designated.Ref.SafeRel T where
  Rs := LPart 𝔸 W T.Fml
  er := id
  Kn D q := supp q.1 ⊆ D
  safe Post D c q := ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O →
    V5f8fd950.SC.Pool.TotCl I.Mt T.sem T.lvl (fun O' _ => postPT Post q.2 O O') (fun _ _ => ∅) D c q.1 m O

end SSA.V5f8fd950.Ref
