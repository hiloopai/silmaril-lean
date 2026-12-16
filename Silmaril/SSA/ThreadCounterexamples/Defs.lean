module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Ctx.Thms
public import Silmaril.SSA.DeadlockOutcomes.Thms

/-!
# Two typed counterexamples from Neel Krishnaswami’s *ssa-v2*

These closed programs instantiate `notes/concurrent/equations.md` §4.13
in the original standard signature at revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.ThreadCounterexamples

open Nom Ref SSA.Std
open scoped ProdAlg

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

/-- Empty resources with a specified level. -/
def emptyF (n : ℕ) : FmlIn (thr 𝔸) Γ := BodyIn.emp.fml n

/-- The closed precondition and the observation token required at return. -/
def root (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (Γ : Ctx sig) : CAssn (thr 𝔸) Γ :=
  Ref.obsA (thr 𝔸) Γ ⊤ ∅

/-- A closed exit gives back the observation token and owns no other resources. -/
def returns (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (A : sig.Ty) :
    LTyR (thr 𝔸).parts [] (.arr A) :=
  .arr A ((root 𝔸 [A]).star Assn.emp) Fx.one

/-- Original, fault-masking scheduler output on a closed region in the full standard model. -/
def output {A : sig.Ty} (r : CTm (thr 𝔸) [] (.arr A) .reg) (w : Heap 𝔸) :
    Option (Set (Option (Res 𝔸 ((model 𝔸).ty A × Heap 𝔸)))) :=
  (model 𝔸).M.withSched.out (run (ClosedPoolSafety.closedPool r)) w

/-! ## A shared lock -/

/-- The child takes a half-share of the level-zero lock and returns it at level one. -/
def half : FmlIn (thr 𝔸) [.base .lck] :=
  (BodyIn.emp.lock (1/2) half_pos' half_le_one (.var .z) 0).fml 1

def borrowerPre (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : CAssn (thr 𝔸) [.base .lck] :=
  (Ref.obsA (thr 𝔸) _ 1 ∅).star half.assn

def borrowerType (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    LTyR (thr 𝔸).parts [.base .lck] (.arr .unit) :=
  .arr .unit ((Ref.obsA (thr 𝔸) _ 1 ∅).star half.wk.assn) Fx.one

/-- The fragments compared by the proposed shared acquire–release equation. -/
def borrower (take : Bool) : CTm (thr 𝔸) [.base .lck] (.arr .unit) .reg :=
  if take then .acquire (.var .z) (.release (.var .z) (.app .stoup .unit))
  else .app .stoup .unit

/-- Recombine the shares after joining. The parent releases and destroys the lock. -/
def parent : CTm (thr 𝔸) [.base .tid, .base .lck] (.arr .unit) .reg :=
  .join (.var .z) (.release (.var (.s .z)) (.destroy (.var (.s .z)) (.app .stoup .unit)))

/-- Main takes the lock before forking. The hole is in the child. -/
def sharedCtx : CCtx (thr 𝔸) [.base .lck] (.arr .unit) [] (.arr .unit) .reg :=
  .newlock (emptyF 0) (.acquire (.var .z) (.forkL half half .hole parent))

def shared (take : Bool) : CTm (thr 𝔸) [] (.arr .unit) .reg :=
  sharedCtx.plug (borrower take)

/-! ## Comparable thread identifiers -/

def idsTy : sig.Ty := .prod (.base .tid) (.base .tid)

/-- The relay receives the handle for the first child. -/
def firstHandle : FmlIn (thr 𝔸) [.base .tid] := (BodyIn.emp.hdl (.var .z) 0).fml 1

def relayPre (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : CAssn (thr 𝔸) [.base .tid] :=
  firstHandle.assn.star (root 𝔸 _)

/-- The continuation joins its argument and returns it alongside the original id. -/
def finish (x b : Var Γ (.base .tid)) : CTm (thr 𝔸) Γ (.arr idsTy) .reg :=
  .join (.var x) (.app .stoup (.pair (.var x) (.var b)))

/-- The proposed id law in the context of the original child `b`. -/
def relay (proxy : Bool) : CTm (thr 𝔸) [.base .tid] (.arr idsTy) .reg :=
  if proxy then .fork firstHandle (emptyF 1) (.join (.var .z) (.app .stoup .unit))
    (finish .z (.s .z))
  else finish .z .z

/-- Fork an immediately terminating child. The hole is in the parent. -/
def idsCtx : CCtx (thr 𝔸) [.base .tid] (.arr idsTy) [] (.arr idsTy) .reg :=
  .forkR (emptyF 0) (emptyF 0) (.app .stoup .unit) .hole

def ids (proxy : Bool) : CTm (thr 𝔸) [] (.arr idsTy) .reg :=
  idsCtx.plug (relay proxy)

/-- Equality of the two returned names as an observation on the nominal result. -/
def SameID (r : Res 𝔸 ((𝔸 × 𝔸) × Heap 𝔸)) : Prop :=
  ∃ B a w, r = Res.mk B ((a, a), w)

end
end SSA.ThreadCounterexamples
