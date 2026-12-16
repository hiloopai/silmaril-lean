module

public import Silmaril.SSA.Krishnaswami9BA.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.Eff.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Std.EqExample

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqExample.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `free(x); exit 7`, from `x ↦ 7 ∗ obs(⊤, ∅)`. -/
theorem Graded.freeExit_der :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (lty7D16 (𝔸 := 𝔸)).wk freeExit9BA mid7D16 (Fx.both Fx.detNb Fx.one)) :=
  Graded.proof_freeExit_der

/-- `let v = read(x); free(x); exit v`, from `x ↦ 7 ∗ obs(⊤, ∅)`. -/
theorem Graded.readFree_der :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (lty7D16 (𝔸 := 𝔸)).wk readFree9BA mid7D16
        (Fx.both Fx.one (Fx.both Fx.detNb Fx.one))) :=
  Graded.proof_readFree_der

/-- `let x = alloc(7); free(x); exit 7`, from `obs(⊤, ∅)`. -/
theorem Graded.prog3'_der :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part lty7D16 prog3'9BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅)
        (Fx.both Fx.detNb (Fx.both Fx.detNb Fx.one))) :=
  Graded.proof_prog3'_der

/-- `exit 7`, from `obs(⊤, ∅)`. -/
theorem Graded.exit7_der :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part lty7D16 exit79BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) Fx.one) :=
  Graded.proof_exit7_der

/-- **The equation**: `let x = alloc(7); let v = read(x); free(x); exit v = exit 7`, from
`obs(⊤, ∅)`.  It is derived with the heap equations and no law of threads. -/
theorem Graded.prog3_eq (b : Bool) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.eqReg b lty7D16 prog39BA exit79BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅)) :=
  Graded.proof_prog3_eq b

end

end Std

end SSA
