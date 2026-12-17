module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Inv.Thms

/-!
# Open pools with release/acquire views

An independent extension of Neel Krishnaswami's SSA pools and non-atomic
`RAV.Over` machines. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/ra-open-runs.md`.
-/

@[expose] public section

namespace SSA.RAOpenRuns

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] [Nominal A X] {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}

/-- The memory component at each slot, including the observer. -/
def owned (σ : Cfg A S W F X) (g : Part A W F) (i : Slot A) : W :=
  (σ.part g i).1

/-- A synchronization changes ownership without changing history. -/
inductive Transfer (A : Type)
  | keep
  | publish (src dst : Slot A)
  | collect (src dst : Slot A)

/-- Publishing replaces the destination view, even for an empty transfer.
Collecting takes the pointwise maximum and clears the consumed publication. -/
def Transfer.apply (r : Transfer A) (v : Slot A → RA.View A) : Slot A → RA.View A :=
  match r with
  | .keep => v
  | .publish i j => Function.update v j (v i)
  | .collect i j => Function.update (Function.update v i RA.View.zero) j (v j ⊔ v i)

/-- The resource equations certified by a transfer. -/
def Transfer.Moves (r : Transfer A) (f g : Slot A → W) : Prop :=
  match r with
  | .keep => f = g
  | .publish i j => i ≠ j ∧ f j = emp ∧ Join (g j) (g i) (f i) ∧
      ∀ k, k ≠ i → k ≠ j → g k = f k
  | .collect i j => i ≠ j ∧ g i = emp ∧ Join (f j) (f i) (g j) ∧
      ∀ k, k ≠ i → k ≠ j → g k = f k

/-- The executing agent is either a pool thread or the single external observer. -/
def tableRoute (i : Slot A) : Pool.Lbl A W F → Transfer A
  | .fork a _ | .stop a _ => .publish i (.ent a)
  | .join a _ => .collect (.ent a) i
  | .detach _ => .keep
  | .newlock ℓ _ _ | .release ℓ _ => .publish i (.lock ℓ)
  | .acquire ℓ _ | .destroy ℓ _ => .collect (.lock ℓ) i

/-- The observer keeps the resources of its own detached stop.
A continuation acquires the view saved with an outbox result. -/
def observerRoute (σ : Cfg A S W F X) : MvLbl A W F X → Option (Transfer A)
  | .quiet => none
  | .node (.stop a _) =>
    some (if (σ.th.val a).isSome then .publish .env (.ent a) else .keep)
  | .node l => some (tableRoute .env l)
  | .cont t _ _ _ => some (.collect (.out t) .env)

/-- For fork and newlock, `a` is the fresh name made by the step.
Memory instructions have no synchronization route. -/
noncomputable def threadRoute (σ : Cfg A S W F X) (t a : A) : Option (Transfer A) :=
  (σ.pool.val t).bind fun cp => cp.1.elim (fun _ => some (.publish (.thr t) (.out t)))
    (fun op _ => match op with
      | ⟨.inl _, _⟩ => none
      | ⟨.inr .fork, _⟩ => some (.publish (.thr t) (.thr a))
      | ⟨.inr .stop, _⟩ => some (if (σ.th.val t).isSome then .publish (.thr t) (.ent t)
                                  else .collect (.thr t) .rest)
      | ⟨.inr .join, b⟩ => some (.collect (.ent b) (.thr t))
      | ⟨.inr .detach, _⟩ => some .keep
      | ⟨.inr .newlock, _⟩ => some (.publish (.thr t) (.lock a))
      | ⟨.inr .release, ℓ⟩ => some (.publish (.thr t) (.lock ℓ))
      | ⟨.inr .acquire, ℓ⟩ | ⟨.inr .destroy, ℓ⟩ => some (.collect (.lock ℓ) (.thr t))) none

end SSA.RAOpenRuns
