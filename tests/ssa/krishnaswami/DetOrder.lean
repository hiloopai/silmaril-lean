module

import Silmaril.SSA.KrishnaswamiClosedRuns.Std.DetOrder.Thms

/-! Use Neel Krishnaswami's determinacy rule at the revised standard interpretation. -/

namespace SSA.V4b3f8f5b.SC.DetOrderClient

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

-- The equality and term types are shared with the earlier interpretation.
-- Select the revised predicates explicitly.
example {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr A).parts Γ l} {P : CAssn (thr A) Γ}
    {r d : CTm (thr A) Γ ξ l .reg} {δ ε : Fx}
    (hr : (scRuns (thr A)).ValidReg L r P) (er : CEffRegR L r P δ) (nr : δ.has .nb)
    (hd : CValidRegT L d P) (ed : CEffRegR L d P ε) (det : ε.has .det) (nd : ε.has .nb)
    (absorb : CEqRegRuns (poolEqRuns A) L (CTm.choice r d) d P) :
    CEqRegRuns (poolEqRuns A) L r d P :=
  Std.detSoundOrder hr er nr hd ed det nd absorb

-- Use the author's ofConv signature directly. Supply a rule family
-- excluding fixUnif and roInv but leave det enabled at either flag.
example {R : Bool → CRuleD16 → Prop} (unif : ∀ b, ¬ R b .fixUnif) (ro : ∀ b, ¬ R b .roInv)
    (law : ∀ b, R b .law → EqSemRuns.SatOrder (poolEqRuns A) (eff A) (ax A) b)
    {j : CJudg (thr A) (eff A)}
    (derive : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R j) :
    Ref.CJudg.SemOrder (fun _ => poolEqRuns A) j :=
  Std.CDerOn.soundOrder_std_ofConv Pool.DetConv.standard law
    (fun b h => (unif b h).elim) (fun b h => (ro b h).elim) derive

end SSA.V4b3f8f5b.SC.DetOrderClient
