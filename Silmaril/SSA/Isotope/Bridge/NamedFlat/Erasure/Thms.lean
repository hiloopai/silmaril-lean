module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Erasure.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Erasure

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL Silmaril.Elgot
open LambdaSSA.Semantics (Env)

universe u v

variable {m : Type u → Type u} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
  {F : Type v} {V K α : Type u} {n : Nat} [DecidableEq V] [DecidableEq K]

/-- The literal named versioning and elaboration preserve the numbered
execution in an Elgot monad with an absorbing failure. -/
theorem compile_run_erased (raw : LambdaSSA.Semantics.Erasure.Primitive m F α)
    (bad : {A : Type u} → m A) (bad_bind : ∀ {A B : Type u} (k : A → m B), (bad >>= k) = bad)
    (source : CFG V K F) (exits : List K) (captures : Fin n → V)
    {target : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}
    (accepted : compile source exits captures = some target)
    (store : V × Nat → Value α) (env : Env α) (inputs : ∀ i : Fin n, env i.val = store (captures i, 0)) :
    (CFG.Cyclic.runSSA (erasureModel raw bad) (CFG.Cyclic.Versioning.compile source) store >>=
      fun p => pure (treeExitNumber exits p)) = LambdaSSA.Semantics.Erasure.region bad bad raw env target.erase :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Erasure.run_erased raw bad bad_bind _ exits
    (fun i => (captures i, 0)) accepted store env inputs

end Silmaril.Isotope.Bridge.NamedFlat
