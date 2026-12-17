module

public import Silmaril.SSA.CASChoiceTyping.Thms
public import Silmaril.SSA.CASContinuation.Thms
public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.StageEraseRun.Thms

@[expose] public section
namespace SSA.CASTypedContext

open Nom SepAlg CASChoice CASChoiceTyping CASContinuation
open Designated.Ref Designated.RAV.Atomic RAV RAV.Atomic
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] (P : Pure A)
noncomputable section

/-- At the initial main-thread view, erase the instructions and run
the program on the machine without any ghost action. -/
def physical {l : P.sig.LTy} (r : CTm P.threads [] .nil l .reg) (V : RA.View A) :
    St A (RAV.Atomic.asig A) (P.interp.lab l) × Views A :=
  (St.init (r.erased.den₀ P.threads (P.interp.cenv .nil .unit)), Views.init V)

/-- Apply the same last-value return projection as `CASContinuation.observed`,
here to the runs of the ghost-free program. -/
def projected {l : P.sig.LTy} (r : CTm P.threads [] .nil l .reg) (V : RA.View A) (m : Mem A) :
    Option (Set (Option (Res A (P.interp.lab l × Heap A)))) :=
  (outR (RAV.Atomic.mach A) (physical P r V) m).map (fun O => Option.map (over A).eraseRun '' O)

/-- An owned memory current at the initial view, next to any compatible frame.
The resource assertion is tested only on the owned part. -/
def Initial (F : CAssn P.threads []) (V : RA.View A) (m : Mem A) : Prop :=
  ∃ p g : Mem A, Join p g m ∧ (over A).Cur V p ∧
    (((erase p, emp), emp), Obs.obs ⊤ ∅) ∈ F.sat .unit

/-- A resource-typed context at the common hole judgment of the two choices. -/
abbrev At {τ σ : P.sig.Ty} (Ax : CAx P.threads) (F : CAssn P.threads []) (φ : Fx)
    (C : Context P (.arr τ) (.arr σ)) (Q : CAssn P.threads [σ]) (ψ : Fx)
    (G : CAssn P.threads []) :=
  RunOrder.Ref.CCtxDer (specs P) (effects P) Ax (fun _ => Ref.CRuleD16.NoRoInv)
    (.arr τ F.wk φ) F (.reg (.arr σ Q ψ) C G)

/-- The empty resource formula for a surrounding fork. -/
def emptyShare : FmlIn P.threads [] :=
  ⟨fun _ => .emp, fun _ _ => rfl, 0, fun _ => rfl⟩

/-- A child runs the hole, discards the result and exits at unit.
The parent joins that child before returning. -/
def joined (τ : P.sig.Ty) : Context P (.arr τ) (.arr .unit) :=
  .forkL (emptyShare P) (emptyShare P)
    (.sletR (.lam (.app .stoup .unit)) .hole) (.join (.var .z) (.app .stoup .unit))

end
end SSA.CASTypedContext
