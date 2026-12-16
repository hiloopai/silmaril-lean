module

public import Silmaril.SSA.Krishnaswami9BA.Std.AxAgree.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Std.AxAgree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/AxAgree.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

/-! ## The axioms: two trees of the model that agree, before one continuation -/

/-- **The heap equations, as two trees of the model before one continuation.**  For each instance
of a heap rule, the trees of the two sides are two trees of the model that agree along frames at
the state of each part of the precondition, before one continuation. -/
theorem agreeAt_ax9BA {L : LTyRD16 (thrD16 𝔸).parts Γ k} {s s' : CTm9BA (thrD16 𝔸) Γ ξ k .reg}
    {P : CAssnD16 (thrD16 𝔸) Γ} (h : ax9BA 𝔸 L s s' P) : AgreeAt9BA s s' P :=
  proof_agreeAt_ax9BA h

end Std

end SSA
