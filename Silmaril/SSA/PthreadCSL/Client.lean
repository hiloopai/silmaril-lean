module

public import Silmaril.SSA.PthreadCSL.Thms
public import Silmaril.SSA.SeparationInstitution.Dynamic.Thms

/-!
# Publish and retire a protected slot

Adapted from Neel Krishnaswami's `lean/SSA/Std/ExampleLock.lean`.
The writer takes an arbitrary numeral. The parent joins before teardown.
-/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.PthreadCSL

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
open scoped ProdAlg

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

abbrev WorkerCtx : Ctx sig := [.base .lck, .base .loc]
abbrev ParentCtx : Ctx sig := .base .tid :: WorkerCtx

def publish (n : ℕ) : CTm (thr 𝔸) WorkerCtx (.arr .unit) .reg :=
  .acquire (.var .z) (.op SEOp.write (.pair (.var (.s .z)) (numT n))
    (.release (.var (.s .z)) (.app .stoup .unit)))

def cleanup : CTm (thr 𝔸) ParentCtx (.arr .unit) .reg :=
  .op SEOp.free (.var (.s (.s .z))) (.app .stoup .unit)

def retire : CTm (thr 𝔸) ParentCtx (.arr .unit) .reg :=
  .join (.var .z) (.destroy (.var (.s .z)) (cleanup 𝔸))

def parentOwns : CAssn (thr 𝔸) ParentCtx :=
  outside half (.var (.s .z)) lockR.wk.wk ⊤ ∅ ((handle (.var .z) halfF.wk).star Assn.emp)

def program (n : ℕ) : CTm (thr 𝔸) [] (.arr .unit) .reg :=
  .op SEOp.alloc (numT 0)
    (.newlock lockR (.fork halfF halfF (publish 𝔸 n) (retire 𝔸)))

def scheduled (n : ℕ) := run (St.init (Tree.forget ((program 𝔸 n).den PUnit.unit)))

end Silmaril.SSA.PthreadCSL
