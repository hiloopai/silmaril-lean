module

public import Silmaril.SSA.KrishnaswamiDec16.Std.EqExample.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Std.EqExample

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqExample.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `free(x); exit 7`, from `x ↦ 7 ∗ obs(⊤, ∅)`. -/
theorem freeExit_derD16 :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (lty7D16 (𝔸 := 𝔸)).wk freeExitD16 mid7D16 (SFx.both SFx.detNb SFx.one)) :=
  proof_freeExit_derD16

/-- `let v = read(x); free(x); exit v`, from `x ↦ 7 ∗ obs(⊤, ∅)`. -/
theorem readFree_derD16 :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (lty7D16 (𝔸 := 𝔸)).wk readFreeD16 mid7D16
        (SFx.both SFx.one (SFx.both SFx.detNb SFx.one))) :=
  proof_readFree_derD16

/-- `let x = alloc(7); free(x); exit 7`, from `obs(⊤, ∅)`. -/
theorem prog3'_derD16 :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part lty7D16 prog3'D16 (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅)
        (SFx.both SFx.detNb (SFx.both SFx.detNb SFx.one))) :=
  proof_prog3'_derD16

/-- `exit 7`, from `obs(⊤, ∅)`. -/
theorem exit7_derD16 :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part lty7D16 exit7D16 (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) SFx.one) :=
  proof_exit7_derD16

/-- **The equation**: `let x = alloc(7); let v = read(x); free(x); exit v = exit 7`, from
`obs(⊤, ∅)`.  It is derived with the heap equations and no law of threads. -/
theorem prog3_eqD16 (b : Bool) :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) (fun _ => CRuleD16.NoDet)
      (.eqReg b lty7D16 prog3D16 exit7D16 (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅)) :=
  proof_prog3_eqD16 b

end

end Std

end SSA
