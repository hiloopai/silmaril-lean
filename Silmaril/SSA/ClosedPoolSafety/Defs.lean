module

public import Silmaril.SSA.ClosedPoolSafety.Segments.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Closed.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms

/-!
# Closed programs in Neel Krishnaswami's concurrent SSA

The alternative interpretation for *ssa-v2*, notes/concurrent T1 and T1′,
changes only the nonblocking predicate. The syntax, typing rules,
scheduler, pool transitions and both ghost machines are Krishnaswami's.
-/

@[expose] public section

namespace SSA.ClosedPoolSafety

open Nom SepAlg Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- Keep the standard read-only and determinism predicates. Interpret
nonblocking universally over reachable nodes and compatible frames. -/
def allRunsPsi (I : Model 𝔸 S W) : Pred → I.Mt.SegPred
  | .ro => stdPsi I .ro
  | .det => stdPsi I .det
  | .nb => mustNb I.Mt

/-- A segment interpretation satisfying the effect laws. Effect transfer needs a separate proof. -/
def allRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) : EffSem I where
  Ψ := allRunsPsi I
  laws
    | .ro => (EffSem.std hE hI hW hL).laws .ro
    | .det => (EffSem.std hE hI hW hL).laws .det
    | .nb => mustNb_laws (Model.mt_equivariant hE) hW (Model.mt_persAct hL hW)
  names
    | .ro => (EffSem.std hE hI hW hL).names .ro
    | .det => (EffSem.std hE hI hW hL).names .det
    | .nb => mustNb_names (Model.mt_equivariant hE)
  ro_end := (EffSem.std hE hI hW hL).ro_end

/-- The scheduler starts with just the main thread and no locks. -/
noncomputable def closedPool {A : S.Ty} (r : CTm T [] (.arr A) .reg) : St 𝔸 I.sig (I.ty A) :=
  St.init (Tree.forget (r.den (PUnit.unit : I.env [])))

end SSA.ClosedPoolSafety
