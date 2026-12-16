module

public import Silmaril.SSA.ConcurrentCompleteness.Defs

/-!
# Replacing new-lock annotations in Neel Krishnaswami's thread trees

An auxiliary signature map for the inductive programs of *ssa-v2*, P4 and P6.
See the [guide](../README.md).
-/

@[expose] public section

namespace SSA.ConcurrentCompleteness

universe u

variable {𝔸 Fml X : Type u} {S : ActSig.{u}}

/-- Change only the formula on a new-lock action. -/
def mapLockArg (f : Fml → Fml) :
    (k : (thrSigF 𝔸 Fml S).Kind) → (thrSigF 𝔸 Fml S).Arg k → (thrSigF 𝔸 Fml S).Arg k
  | .inr .newlock, R => f R
  | _, v => v

/-- The action kind, hence its result type, is unchanged. -/
def mapLockAct (f : Fml → Fml) (a : (thrSigF 𝔸 Fml S).Act) : (thrSigF 𝔸 Fml S).Act :=
  ⟨a.kind, mapLockArg f a.kind a.arg⟩

/-- Apply the signature map throughout a tree. -/
noncomputable def mapLocks (f : Fml → Fml) (c : Tree (thrSigF 𝔸 Fml S).R X) :
    Tree (thrSigF 𝔸 Fml S).R X :=
  Tree.mapSig (mapLockAct f) (fun _ => Equiv.refl _) c

end SSA.ConcurrentCompleteness
