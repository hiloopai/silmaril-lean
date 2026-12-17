module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.OpLift.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Std.EqExample

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/EqExample.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std
open V029ee33c.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem freeExit_der :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetRoA1)
      (.reg .part (lty7 (𝔸 := 𝔸)).wk freeExit mid7 (Fx.both Fx.detNb Fx.one)) :=
  proof_freeExit_der

theorem readFree_der :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetRoA1)
      (.reg .part (lty7 (𝔸 := 𝔸)).wk readFree mid7
        (Fx.both Fx.one (Fx.both Fx.detNb Fx.one))) :=
  proof_readFree_der

theorem prog3'_der :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetRoA1)
      (.reg .part lty7 prog3' (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)
        (Fx.both Fx.detNb (Fx.both Fx.detNb Fx.one))) :=
  proof_prog3'_der

theorem exit7_der :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetRoA1)
      (.reg .part lty7 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) Fx.one) :=
  proof_exit7_der

theorem prog3_eq_noRo (b : Bool) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetRoA1)
      (.eqReg b lty7 prog3 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) :=
  proof_prog3_eq_noRo b

theorem prog3_eq (b : Bool) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetA1)
      (.eqReg b lty7 prog3 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) :=
  (prog3_eq_noRo b).mono fun _ _ h => h.1

end

end SSA.V029ee33c.SC.Std
