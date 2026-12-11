module

public import Silmaril.Logic.Lem.Indreln.Positive.Thms

/-! # Recognizing direct positive calls to candidate predicates -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Positive
open Core
variable {n m : Nat} {F : Fragment} {σ : Signature n m} {I : Telescope n}

/-- Check a prefix of the de Bruijn environment. Entering a lambda
extends the allowed prefix by one. -/
def readsWithin (k : Nat) {d} {Γ : Ctx n d} {a : Ty n} : Term F Γ a → Bool
  | .var i => i.val < k
  | .global _ | .bool _ => true
  | .lam t => readsWithin (k+1) t
  | .app f x => readsWithin k f && readsWithin k x

/-- Candidates may appear in function position, applied to fixed arguments.
A candidate passed to an arbitrary higher-order function fails this check. -/
def directReads (k : Nat) {d} {Γ : Ctx n d} {a : Ty n} : Term F Γ a → Bool
  | .var _ | .global _ | .bool _ => true
  | .lam t => directReads (k+1) t
  | .app f x => directReads k f && readsWithin k x

def Clause.direct (r : Clause F σ I) : Bool :=
  let k := I.arity + r.locals.arity
  directReads k r.premise && decide (∀ j, readsWithin k (r.head.args j) = true)

end Silmaril.Logic.Lem.Indreln.Positive
