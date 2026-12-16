module

public import Silmaril.SSA.ActionTransport.Defs

/-!
# Transport through the derivation and the premises of a law

Neel Krishnaswami, *ssa-v2*, concurrent model §5.14 and theorems §6.6 (X1).
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.ActionTransport
open Designated Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}

namespace Proofs

variable {H : CEffAlg T} (C : Actions H)
variable {G : OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}

private theorem adjust (ok : C.Allowed R) {μ : Mode} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {P : CAssn T Γ} {r : CTm T Γ ξ l .reg} {ε : H.E Γ}
    {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    (h : Lockset.Ref.CDerOn G H Ax R (.reg μ L r P (H.seq (H.act f v) ε))) :
    Lockset.Ref.CDerOn G H Ax R (.reg μ L r P (H.seq (C.act f v) ε)) := by
  rcases ok P f v with eq | ⟨weaken, bound⟩
  · rwa [← eq]
  · exact .subEffectReg weaken μ h (H.seq_mono bound (H.le_refl _ _))

private theorem moveLaw {Ty : CJudg T C.source → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CLaw C.source Ax Ty b L r r' P)
    (ht : ∀ j, Ty j → Lockset.Ref.CDerOn G H Ax R (C.map j)) :
    CLaw H Ax (Lockset.Ref.CDerOn G H Ax R) b L r r' P := by
  cases h with
  | commuteRo r c₁ ro₁ c₂ ro₂ => exact .commuteRo r (ht _ c₁) ro₁ (ht _ c₂) ro₂
  | _ => rule_by_tag SSA.Designated.Ref.CLaw <;> first | assumption | exact ht _ ‹_›

theorem transport (ok : C.Allowed R)
    {j : CJudg T C.source} (h : Lockset.Ref.CDerOn G C.source Ax R j) :
    Lockset.Ref.CDerOn G H Ax R (C.map j) := by
  induction h with
  | op hr μ a v e side exch h ih =>
    exact adjust C ok (.op hr μ a v e side exch ih)
  | opFresh hr μ a v e hf side exch h ih =>
    exact adjust C ok (.opFresh hr μ a v e hf side exch ih)
  | law h hr hs hu hv ih ih' ih'' =>
    exact .law h (moveLaw C hr ih) (fun _ h => h) ih' ih''
  | _ => rule_by_tag SSA.Lockset.Ref.CDerOn <;> assumption

end Proofs

end SSA.ActionTransport
