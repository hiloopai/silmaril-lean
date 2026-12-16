module

public import Silmaril.SSA.Krishnaswami9BA.Std.EqExample.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Std.EqExample

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqExample.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `free(x); exit 7`, from `x ↦ 7 ∗ obs(⊤, ∅)`. -/
theorem freeExit_der9BA :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (lty7D16 (𝔸 := 𝔸)).wk freeExit9BA mid7D16 (Fx.both Fx.detNb Fx.one)) :=
  proof_freeExit_der9BA

/-- `let v = read(x); free(x); exit v`, from `x ↦ 7 ∗ obs(⊤, ∅)`. -/
theorem readFree_der9BA :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (lty7D16 (𝔸 := 𝔸)).wk readFree9BA mid7D16
        (Fx.both Fx.one (Fx.both Fx.detNb Fx.one))) :=
  proof_readFree_der9BA

/-- `let x = alloc(7); free(x); exit 7`, from `obs(⊤, ∅)`. -/
theorem prog3'_der9BA :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part lty7D16 prog3'9BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅)
        (Fx.both Fx.detNb (Fx.both Fx.detNb Fx.one))) :=
  proof_prog3'_der9BA

/-- `exit 7`, from `obs(⊤, ∅)`. -/
theorem exit7_der9BA :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part lty7D16 exit79BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) Fx.one) :=
  proof_exit7_der9BA

/-- **The equation**: `let x = alloc(7); let v = read(x); free(x); exit v = exit 7`, from
`obs(⊤, ∅)`.  It is derived with the heap equations and no law of threads. -/
theorem prog3_eq9BA (b : Bool) :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.eqReg b lty7D16 prog39BA exit79BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅)) :=
  proof_prog3_eq9BA b

end

end Std

end SSA
