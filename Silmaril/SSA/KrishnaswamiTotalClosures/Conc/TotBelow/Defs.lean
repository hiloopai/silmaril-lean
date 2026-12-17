module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyRuns.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ValidTot.Thms
public import Silmaril.SSA.KrishnaswamiTotalClosures.Thread.PoolTotBelow.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Conc/TotBelow.lean
   Revision 18441d559317ae12b4923737e10daf7ca64b1f30. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {l : S.LTy}

/-- Run validity plus one total witness at each holding. The same witness serves
all ceilings and locksets admitted by that holding. -/
def _root_.SSA.Ref.scTotBelow (T : ThrModel I.toInterpretation 𝒩) : SafeRel T where
  Rs := LPart 𝔸 W T.Fml
  er := id
  Kn D q := supp q.1 ⊆ D
  safe {l} Post D c q := ValidP Post D c q ∧
    ∃ (D₁ : Finset 𝔸) (w : T.Tr (I.lab l)), D ⊆ D₁ ∧ Pool.LeRet I.Mt T.sem D₁ c w q.1 ∧
      (scTot T).safe Post D₁ w q

/-- Hereditary closure at every level and lockset the token allows. -/
def _root_.SSA.Ref.scTotCl (T : ThrModel I.toInterpretation 𝒩) : SafeRel T where
  Rs := LPart 𝔸 W T.Fml
  er := id
  Kn D q := supp q.1 ⊆ D
  safe Post D c q := ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O →
    SSA.SC.Pool.TotCl I.Mt T.sem T.lvl (fun O' _ => postPT Post q.2 O O') (fun _ _ => ∅) D c q.1 m O

end Designated.Ref

end SSA
