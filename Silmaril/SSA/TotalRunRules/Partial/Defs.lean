module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaRules.Thms

/-! The mode restriction proposed by Neel Krishnaswami in total-runs.md §6 (P4). -/

@[expose] public section

namespace SSA.TotalRunRules

open Designated Designated.Ref Nom
open SSA.Ref (CRuleD16)

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N} {𝓔 : CEffAlg T}

/-- Both typing modes have flag false. Inspect the conclusion only at the
read-only strengthening rule. The premise about the lockset remains in CStep. -/
def PartialInv (rule : CRuleD16) (j : CJudg T 𝓔) : Prop :=
  rule = .roInv → match j with
    | .reg μ _ _ _ _ => μ = .part
    | _ => False

/-- Least closure under the original steps enabled by R, with partial-only
read-only strengthening. In particular, total typing and both equation flags
are still available. X indexes all premises, including those of a law. -/
inductive DerOn (Sg : Specified.Ref.OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T)
    (R : Bool → CRuleD16 → Prop) : CJudg T 𝓔 → Prop where
  | node {c j} {X : CJudg T 𝓔 → Prop} : R j.flag c → PartialInv c j →
      RunOrder.Ref.CStep Sg 𝓔 Ax X c j → (∀ i, X i → DerOn Sg 𝓔 Ax R i) → DerOn Sg 𝓔 Ax R j

end SSA.TotalRunRules
