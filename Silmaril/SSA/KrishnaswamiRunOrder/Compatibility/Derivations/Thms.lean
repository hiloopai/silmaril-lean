module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaRules.Thms

/-!
# Reusing derivations across Neel Krishnaswami's change of law table

Silmaril additions for the switch in *ssa-v2*, `notes/concurrent/refinement.md` §4.14.
See `docs/ssa/ssa-v2/krishnaswami-run-order.md`.
-/

public section

namespace SSA.RunOrder.Ref

open Designated Designated.Ref Nom SepAlg
open scoped Pointwise ProdAlg
open SSA.Specified.Ref (OpSpecs)
open SSA.Ref (CRuleD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}
  {𝓔 : CEffAlg T} {Ax : CAx T} {Ty : CJudg T 𝓔 → Prop} {b : Bool}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {s t : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- Each revised law is a historical law with identical parameters. -/
theorem CLaw.toHistorical (h : CLaw 𝓔 Ax Ty b L s t P) :
    Designated.Ref.CLaw 𝓔 Ax Ty b L s t P := by
  cases h <;> (rule_by_tag SSA.Designated.Ref.CLaw <;> assumption)

/-- The inner laws are unchanged for every choice of typing predicate. -/
theorem CLaw.ofHistoricalInner (h : Designated.Ref.CLaw 𝓔 Ax Ty false L s t P) :
    CLaw 𝓔 Ax Ty false L s t P := by
  cases h <;> (rule_by_tag SSA.RunOrder.Ref.CLaw <;> assumption)

variable {Sg : OpSpecs T} {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔}

/-- Transport a derivation without changing its rule set, even for flags that enable the law. -/
theorem CDerOn.toHistorical (h : CDerOn Sg 𝓔 Ax R j) :
    Lockset.Ref.CDerOn Sg 𝓔 Ax R j := by
  induction h <;> (rule_by_tag SSA.Lockset.Ref.CDerOn <;>
    first | assumption | exact CLaw.toHistorical ‹_›)

/-- In the reverse direction it suffices to disable the outer law rule. -/
theorem CDerOn.ofHistorical (noLaw : ¬ R true .law) (h : Lockset.Ref.CDerOn Sg 𝓔 Ax R j) :
    CDerOn Sg 𝓔 Ax R j := by
  induction h <;> (rule_by_tag SSA.RunOrder.Ref.CDerOn <;> try assumption)
  cases ‹Bool› <;> first | exact CLaw.ofHistoricalInner ‹_› | exact (noLaw ‹_›).elim

/-- In particular, the entire unrestricted family embeds into the historical calculus. -/
theorem CDer.toHistorical (h : CDer Sg 𝓔 Ax j) : Lockset.Ref.CDer Sg 𝓔 Ax j :=
  h.toOn.toHistorical.toCDer

end SSA.RunOrder.Ref
