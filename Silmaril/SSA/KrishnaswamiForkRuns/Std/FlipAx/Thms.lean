module

public import Silmaril.SSA.KrishnaswamiForkRuns.Std.FlipAx.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Std.FlipAx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/FlipAx.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std _root_.SSA.V4b3f8f5b.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}

/-- **`flip-swap`, with a variable**: `let b = flip(); r = let b = flip(); r[b̄/b]`, at any
precondition. -/
theorem agreeAtRuns_flipNot (r : CTm (thr 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg)
    (P : CAssn (thr 𝔸) Γ) :
    SSA.SC.AgreeAtRuns (.op SSA.Std.SEOpD16.flip .unit r) (.op SSA.Std.SEOpD16.flip .unit (flipSwap r)) P :=
  proof_agreeAtRuns_flipNot r P

/-- **`flip-swap`, with a variable**: `let b = flip(); r = let b = flip(); r[b̄/b]`, at any
precondition. -/
theorem _root_.SSA.Ve04d168e.SC.Std.agreeAt_flipNot (r : CTm (thr 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg)
    (P : CAssn (thr 𝔸) Γ) :
    AgreeAt (.op SSA.Std.SEOpD16.flip .unit r) (.op SSA.Std.SEOpD16.flip .unit (flipSwap r)) P :=
  (agreeAtRuns_flipNot r P).agreeAt

end SSA.V4b3f8f5b.SC.Std

namespace SSA.SC.Std
export _root_.SSA.V4b3f8f5b.SC.Std (agreeAtRuns_flipNot)
end SSA.SC.Std
