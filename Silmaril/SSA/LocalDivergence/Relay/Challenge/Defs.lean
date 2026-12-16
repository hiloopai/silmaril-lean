module

public import Silmaril.SSA.LocalDivergence.Relay.Bound.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Hidden.Defs
public import Silmaril.SSA.LocalDivergence.Relay.WorkerPaint.Defs

/-!
# Bounding the challenges to one worker

The worker learns the successor's credential identifier before disclosing
its own key. At that read the successor's name is already reserved, and
a bound can be recorded for all certificates matching this pair of names.

The systems and name supports are from Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay
open Nom Pool

/-- Until the announcement, the key is hidden. From then on, the announced
name stays reserved and every certificate for this key has level below `n`. -/
def Guard {X : Type} [Nominal ℤ X] (E : Env ℤ World Formula X) [MulAction (FinPerm ℤ) E.Q]
    (x : ℤ) (D : Finset ℤ) (σ : Config X) (q : E.Q) : Option (ℤ × ℕ) → Prop
  | none => Hidden x D σ ∧ E.Named (D.erase x) ∧ Supports (↑(D.erase x) : Set ℤ) q
  | some (y, n) => y ∈ D ∧ Bounded σ.toTbl y x n

/-- After the announcement only certificates from this successor are accepted. -/
def Task.announced (o : Option (ℤ × ℕ)) : Task → Prop
  | .check _ y _ => ∃ n, o = some (y, n)
  | _ => o = none

/-- Before disclosure, every outgoing message omits the key and only level zero
may be issued. Later the worker may issue at most the recorded bound itself. -/
def Progress (w : Worker) (o : Option (ℤ × ℕ)) : Phase → Prop
  | .take t | .look t | .give _ t => t.announced o
  | .make a n t => t.announced o ∧ n ≤ (o.map Prod.snd).getD 0 ∧ (o = none → w.key ≠ a)
  | .collect a _ t ℓ => t.announced o ∧ (o = none → w.key ≠ a ∧ w.key ≠ ℓ)
  | .write m t => t.announced o ∧ (o = none → w.key ∉ m.names)
  | .blocked => True

end SSA.LocalDivergence.Relay
