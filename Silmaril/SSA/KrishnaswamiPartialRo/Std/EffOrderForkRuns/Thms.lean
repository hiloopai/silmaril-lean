module

public import Silmaril.SSA.KrishnaswamiPartialRo.Std.SoundRunsOrderLaws.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.EffOrderForkRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPartialRo.Std.EffOrderForkRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EffOrderForkRuns.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V60339516

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.V60339516.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

/-- **The example, on runs.**  Let `let a = fork[P, Q] c; join a; r` and `c ; r` be typed in the
partial mode with the rules `R`, under what the one soundness on runs asks of them
(`CDerOn.sound_std_ofDet`).  Then the first has the effect clause on the order on runs at the effect
of `c ; r`.  The thread is hidden. -/
theorem effR_forkJoin_of_der_runs {R : Bool → CRuleD16 → Prop}
    (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R
      (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀ ε))
    (h' : Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.reg .part L (.slet (.lam r.wk) c) P₀ ε')) :
    V4b3f8f5b.SC.CEffRegR L (.fork P Q c (.join (.var .z) r.wk)) P₀ ((Vff77e904.SC.Std.eff 𝔸).fx ε') :=
  proof_effR_forkJoin_of_der_runs hDet hU P Q c r h h'

end SC.Std
end SSA.V60339516
