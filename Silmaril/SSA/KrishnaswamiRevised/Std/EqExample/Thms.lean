module

public import Silmaril.SSA.Krishnaswami.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.EqAx.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Std.EqExample

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqExample.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `free(x); exit 7`, from `x ↦ 7 ∗ obs(⊤, ∅)`. -/
theorem freeExit_derRev :
    CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoDet
      (.reg .part (lty7 (𝔸 := 𝔸)).wk freeExit mid7 (Fx.both Fx.detNb Fx.one)) :=
  proof_freeExit_derRev

/-- `let v = read(x); free(x); exit v`, from `x ↦ 7 ∗ obs(⊤, ∅)`. -/
theorem readFree_derRev :
    CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoDet
      (.reg .part (lty7 (𝔸 := 𝔸)).wk readFree mid7
        (Fx.both Fx.one (Fx.both Fx.detNb Fx.one))) :=
  proof_readFree_derRev

/-- `let x = alloc(7); free(x); exit 7`, from `obs(⊤, ∅)`. -/
theorem prog3'_derRev :
    CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoDet
      (.reg .part lty7 prog3' (Ref.obsA (thr 𝔸) [] ⊤ ∅)
        (Fx.both Fx.detNb (Fx.both Fx.detNb Fx.one))) :=
  proof_prog3'_derRev

/-- `exit 7`, from `obs(⊤, ∅)`. -/
theorem exit7_derRev :
    CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoDet
      (.reg .part lty7 exit7 (Ref.obsA (thr 𝔸) [] ⊤ ∅) Fx.one) :=
  proof_exit7_derRev

/-- **The equation**: `let x = alloc(7); let v = read(x); free(x); exit v = exit 7`, from
`obs(⊤, ∅)`.  It is derived with the heap equations and no law of threads. -/
theorem prog3_eqRev (b : Bool) :
    CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoDet
      (.eqReg b lty7 prog3 exit7 (Ref.obsA (thr 𝔸) [] ⊤ ∅)) :=
  proof_prog3_eqRev b

end

end Std

end SSA
