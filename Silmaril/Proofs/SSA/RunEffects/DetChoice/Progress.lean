module

public import Silmaril.SSA.RunEffectRules.Derivation.Defs
public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Thms

/-! Independent adapter of **Neel Krishnaswami**'s nondivergence theorem
in `lean/SSA/SC/Thread/PoolTotDiv.lean` at
`3a3081d7765744e3923f6407a11dfff9a05bec73` to the total region triple. -/

public section

namespace SSA.RunEffects.DetChoice.Proofs

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r u : CTm T Γ ξ l .reg} {P : CAssn T Γ}

theorem no_div (valid : CValidRegT L u P) : Judgment.NoAutonomousDivergence u P := by
  intro γ q mem E _ D a t H o hg hq _ _ _ b
  obtain ⟨m, O, ha⟩ := SSA.Ref.exists_allows (q : LPart A W T.Fml).2
  exact Machine.SafeDTot.not_divAt (valid γ q mem D hg hq m O ha) subset_rfl H t o a b

end SSA.RunEffects.DetChoice.Proofs
