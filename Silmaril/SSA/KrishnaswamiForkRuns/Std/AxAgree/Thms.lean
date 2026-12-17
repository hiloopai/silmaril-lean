module

public import Silmaril.SSA.KrishnaswamiForkRuns.Std.AxAgree.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Std.AxAgree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/AxAgree.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std _root_.SSA.V4b3f8f5b.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}

/-- **The heap equations, as two trees of the model before one continuation, with the premise
that validity on runs gives.**  For each instance of a heap rule, the trees of the two sides are two
trees of the model before one continuation, and they agree along frames at the state of each part
of the precondition, if neither faults at once from the state of the part alone.  Only
`write-write` uses that premise: its first `write` does not fault from the part alone, so the part
has the cell. -/
theorem agreeAtRuns_ax {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P) : SSA.SC.AgreeAtRuns s s' P :=
  proof_agreeAtRuns_ax h

/-- **The heap equations, as two trees of the model before one continuation.**  For each instance
of a heap rule, the trees of the two sides are two trees of the model that agree along frames at
the state of each part of the precondition, before one continuation. -/
theorem _root_.SSA.Ve04d168e.SC.Std.agreeAt_ax {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P) : AgreeAt s s' P :=
  (agreeAtRuns_ax h).agreeAt

end SSA.V4b3f8f5b.SC.Std

namespace SSA.SC.Std
export _root_.SSA.V4b3f8f5b.SC.Std (agreeAtRuns_ax)
end SSA.SC.Std
