module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaRules.Thms

/-!
# Derivations before and after the partial read-only rule changed

Silmaril comparison of two versions of Neel Krishnaswami's *ssa-v2*.
See `docs/ssa/ssa-v2/krishnaswami-stage-ops.md`.
-/

public section

namespace SSA.Lockset.Ref

open Nom SepAlg Designated.Ref
open SSA.Ref (CRuleD16)
open SSA.Specified.Ref (OpSpecs)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}
  {G : OpSpecs T} {𝓔 : CEffAlg T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔}

/-- Forget the additional read-only premise, keeping the same rules and judgment. -/
theorem CDerOn.toSpecified (h : CDerOn G 𝓔 Ax R j) : Specified.Ref.CDerOn G 𝓔 Ax R j := by
  induction h <;> (rule_by_tag SSA.Specified.Ref.CDerOn <;> assumption)

/-- Transport any old derivation when the typing rule that changed is disabled. -/
theorem CDerOn.ofSpecified (off : ¬ R false .roInv) (h : Specified.Ref.CDerOn G 𝓔 Ax R j) :
    CDerOn G 𝓔 Ax R j := by
  induction h <;> first | exact (off ‹R false .roInv›).elim | (rule_by_tag SSA.Lockset.Ref.CDerOn <;> assumption)

/-- The equation flag does not need a restriction. -/
theorem cDerOn_iff_specified (off : ¬ R false .roInv) :
    CDerOn G 𝓔 Ax R j ↔ Specified.Ref.CDerOn G 𝓔 Ax R j :=
  ⟨CDerOn.toSpecified, CDerOn.ofSpecified off⟩

/-- The unrestricted calculus also embeds in the preceding one. -/
theorem CDer.toSpecified (h : CDer G 𝓔 Ax j) : Specified.Ref.CDer G 𝓔 Ax j :=
  h.toOn.toSpecified.toCDer

end SSA.Lockset.Ref
