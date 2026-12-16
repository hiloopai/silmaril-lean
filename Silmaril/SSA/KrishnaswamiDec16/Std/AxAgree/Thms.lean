module

public import Silmaril.SSA.KrishnaswamiDec16.Std.AxAgree.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Std.AxAgree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/AxAgree.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ : Ctx sigD16} {k : sigD16.LTy}

/-! ## The axioms: two trees of the model that agree, before one continuation -/

/-- **The heap equations, as two trees of the model before one continuation.**  For each instance
of a heap rule, the trees of the two sides are two trees of the model that agree along frames at
the state of each part of the precondition, before one continuation. -/
theorem agreeAt_axD16 {L : LTyRD16 (thrD16 𝔸).parts Γ k} {s s' : CTmD16 (thrD16 𝔸) Γ k .reg}
    {P : CAssnD16 (thrD16 𝔸) Γ} (h : axD16 𝔸 L s s' P) : AgreeAtD16 s s' P :=
  proof_agreeAt_axD16 h

end Std

end SSA
