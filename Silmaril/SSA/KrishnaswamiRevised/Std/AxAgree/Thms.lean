module

public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.LawAgree.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Equal.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.Fml.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Std.AxAgree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/AxAgree.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ : Ctx sig} {k : sig.LTy}

/-! ## The axioms: two trees of the model that agree, before one continuation -/

/-- **The heap equations, as two trees of the model before one continuation.**  For each instance
of a heap rule, the trees of the two sides are two trees of the model that agree along frames at
the state of each part of the precondition, before one continuation. -/
theorem agreeAt_axRev {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P) : AgreeAtRev s s' P :=
  proof_agreeAt_axRev h

end Std

end SSA
