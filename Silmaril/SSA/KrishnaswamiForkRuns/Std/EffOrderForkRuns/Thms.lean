module

public import Silmaril.SSA.KrishnaswamiForkRuns.Std.EffOrderForkRuns.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Std.EffOrderForkRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EffOrderForkRuns.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std _root_.SSA.V4b3f8f5b.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

/-- **The example, on runs.**  Let `let a = fork[P, Q] c; join a; r` and `c ; r` be typed in the
partial mode with the rules `R`, under what the one soundness on runs asks of them
(`CDerOn.soundOrder_std_laws`).  Then the first has the effect clause on the order on runs at the effect
of `c ; r`.  The thread is hidden. -/
theorem effR_forkJoin_of_der_runs {R : Bool → CRuleD16 → Prop}
    (hDet : ∀ b, R b .det → EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    (hRoT : ∀ b, R b .roInv → Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)
    {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (eff 𝔸).E Γ}
    (h : SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R
      (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀ ε))
    (h' : SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .part L (.slet (.lam r.wk) c) P₀ ε')) :
    CEffRegR L (.fork P Q c (.join (.var .z) r.wk)) P₀ ((eff 𝔸).fx ε') :=
  proof_effR_forkJoin_of_der_runs hDet hU hRoT P Q c r h h'

end SSA.V4b3f8f5b.SC.Std

namespace SSA.SC.Std
export _root_.SSA.V4b3f8f5b.SC.Std (effR_forkJoin_of_der_runs)
end SSA.SC.Std
