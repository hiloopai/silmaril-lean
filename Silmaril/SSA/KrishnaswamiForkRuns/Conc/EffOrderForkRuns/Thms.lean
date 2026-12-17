module

public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.EffOrderForkRuns.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Conc.EffOrderForkRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrderForkRuns.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}
  {l : S.LTy} {L : LTyR T.parts Γ l}

/-- **The example, with its premises on runs: the thread is hidden.**
`let a = fork[P, Q] c; join a; r` has the effect clause of `c ; r` on the order on runs, at every
effect: `ro`, `det` and `nb`, each where `c ; r` has it.  The first is equal on runs to the second
(`fork-join`, `Pool.EquivR.fork_join_runs`), and the clause is a lower set.  The two sides are asked
to be valid on runs (R). -/
theorem effR_forkJoin_runs (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {P₀ : CAssn T Γ}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) (r : CTm T Γ ξ l .reg)
    (hv : (scRuns T).ValidReg L (.fork P Q c (.join (.var .z) r.wk)) P₀)
    (hv' : (scRuns T).ValidReg L (.slet (.lam r.wk) c) P₀) {δ : Fx}
    (h : SC.CEffRegR L (.slet (.lam r.wk) c) P₀ δ) :
    SC.CEffRegR L (.fork P Q c (.join (.var .z) r.wk)) P₀ δ :=
  proof_effR_forkJoin_runs hE hW1 P Q c r hv hv' h

end SSA.V4b3f8f5b.Ref

namespace SSA.Ref
export _root_.SSA.V4b3f8f5b.Ref (effR_forkJoin_runs)
end SSA.Ref
