module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.Eq.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Eq.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

/-- The equations: the judgements of equality that are derivable.  `b` is `true` where the laws
of threads and locks may be used; `CEq Sg 𝓔 Ax false` is "derived without a law of threads"
(decision 23 of notes/lab-assertions-fork.md §9). -/
abbrev CEq (Sg : OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (b : Bool) (j : CEqJ T) : Prop :=
  CDer Sg 𝓔 Ax (j.judg b)

variable {Sg : OpSpecs T} {Ax : CAx T}

/-- The rule `law`, with the typings that the law has as premises read as derivability. -/
theorem CDer.law' {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (hl : CLaw 𝓔 Ax (CDer Sg 𝓔 Ax) b L r r' P) (d : CDer Sg 𝓔 Ax (.reg .part L r P ε))
    (d' : CDer Sg 𝓔 Ax (.reg .part L r' P ε')) : CDer Sg 𝓔 Ax (.eqReg b L r r' P) :=
  .law hl (fun _ h => h) d d'

/-- A law is a law where the laws of threads are allowed. -/
theorem CLaw.toTrue {Ty : CJudg T 𝓔 → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CLaw 𝓔 Ax Ty b L r r' P) : CLaw 𝓔 Ax Ty true L r r' P := by
  cases b with
  | false => exact h.thr
  | true => exact h

/-- An equation derived without a law of threads is derived. -/
theorem CDer.thr {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) : CDer Sg 𝓔 Ax j.thr := by
  induction h with
  | law hl h₁ h₂ h₃ => exact .law hl.toTrue h₁ h₂ h₃
  | _ => rule_by_tag SSA.RunOrder.Ref.CDer <;> assumption

/-- An equation derived without a law of threads is derived. -/
theorem CEq.thr {j : CEqJ T} (h : CEq Sg 𝓔 Ax false j) : CEq Sg 𝓔 Ax true j := by
  cases j <;> exact CDer.thr h

end Ref

end SSA.RunOrder
