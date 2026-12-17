module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.OpLift.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqExample.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.SC.Std.EqExample

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/EqExample.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Vff77e904.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local macro "ok" : term => `(by decide)

theorem freeExit_der :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => Ref.CRuleD16.NoDetRoA1)
      (.reg .part (lty7 (𝔸 := 𝔸)).wk freeExit mid7 (Fx.both Fx.detNb Fx.one)) :=
  proof_freeExit_der

theorem readFree_der :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => Ref.CRuleD16.NoDetRoA1)
      (.reg .part (lty7 (𝔸 := 𝔸)).wk readFree mid7
        (Fx.both Fx.one (Fx.both Fx.detNb Fx.one))) :=
  proof_readFree_der

theorem prog3'_der :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => Ref.CRuleD16.NoDetRoA1)
      (.reg .part lty7 prog3' (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)
        (Fx.both Fx.detNb (Fx.both Fx.detNb Fx.one))) :=
  proof_prog3'_der

theorem exit7_der :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => Ref.CRuleD16.NoDetRoA1)
      (.reg .part lty7 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) Fx.one) :=
  proof_exit7_der

theorem prog3_eq_noRo (b : Bool) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => Ref.CRuleD16.NoDetRoA1)
      (.eqReg b lty7 prog3 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) :=
  proof_prog3_eq_noRo b

theorem prog3_eq (b : Bool) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => Ref.CRuleD16.NoDetA1)
      (.eqReg b lty7 prog3 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) :=
  (prog3_eq_noRo b).mono fun _ _ h => h.1

end

end SC.Std

end SSA.Va743ddf4
