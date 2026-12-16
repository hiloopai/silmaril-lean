module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.AxAgree.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Std.AxAgree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/AxAgree.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

/-! ## The axioms: two trees of the model that agree, before one continuation -/

/-- **The heap equations, as two trees of the model before one continuation.**  For each instance
of a heap rule, the trees of the two sides are two trees of the model that agree along frames at
the state of each part of the precondition, before one continuation. -/
theorem agreeAt_ax {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P) : AgreeAt s s' P :=
  proof_agreeAt_ax h

end SC.Std

end SSA.Designated
