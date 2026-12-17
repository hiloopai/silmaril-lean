module

public import Silmaril.SSA.KrishnaswamiStageOps.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.OpLift.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolGoals.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Std.EqExample

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqExample.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.RunOrder.Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Designated.SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `free(x); exit 7`, from `x ↦ 7 ∗ obs(⊤, ∅)`. -/
theorem freeExit_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (lty7 (𝔸 := 𝔸)).wk freeExit mid7 (Fx.both Fx.detNb Fx.one)) :=
  proof_freeExit_der

/-- `let v = read(x); free(x); exit v`, from `x ↦ 7 ∗ obs(⊤, ∅)`. -/
theorem readFree_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (lty7 (𝔸 := 𝔸)).wk readFree mid7
        (Fx.both Fx.one (Fx.both Fx.detNb Fx.one))) :=
  proof_readFree_der

/-- `let x = alloc(7); free(x); exit 7`, from `obs(⊤, ∅)`. -/
theorem prog3'_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part lty7 prog3' (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)
        (Fx.both Fx.detNb (Fx.both Fx.detNb Fx.one))) :=
  proof_prog3'_der

/-- `exit 7`, from `obs(⊤, ∅)`. -/
theorem exit7_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part lty7 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) Fx.one) :=
  proof_exit7_der

/-- **The equation**: `let x = alloc(7); let v = read(x); free(x); exit v = exit 7`, from
`obs(⊤, ∅)`.  It is derived with the heap equations and no law of threads. -/
theorem prog3_eq (b : Bool) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoDet)
      (.eqReg b lty7 prog3 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) :=
  proof_prog3_eq b

end

end SC.Std

end SSA.RunOrder
