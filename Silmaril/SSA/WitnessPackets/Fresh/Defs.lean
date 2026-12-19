module

public import Silmaril.SSA.WitnessPackets.Names.Defs

/-! # One fresh address for Neel Krishnaswami's existential label rule

Independent definitions for *ssa-v2*, base §4.11. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public noncomputable section
namespace SSA.WitnessPackets.Fresh
open Ref Nom SSA.Std RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}

/-- The argument fits into one heap cell. It is enough to give a mathematical
encoding. No pure conversion between locations, locks and thread IDs is used. -/
structure Code (N : Type) [DecidableEq N] [Infinite N] (A : sig.Ty) where
  word : (model N).ty A → Val N
  inj : Function.Injective word
  perm : ∀ (π : FinPerm N) x, word (π • x) = π • word x

/-- Each base sort fits, including pointer-valued words. -/
def baseCode (b : SBase) : Code N (.base b) :=
  match b with
  | .val => ⟨id, fun _ _ h => h, fun _ _ => rfl⟩
  | .loc | .tid | .lck => ⟨Val.name, fun _ _ h => Val.name.inj h, fun _ _ => rfl⟩

/-- The available witnesses supply every potential address outside a set
of exceptions. A proof-only value of one fixed sort can carry the
exceptions. The value and the witnesses need no equivariant selector. -/
def Enough (P : Assn (model N) (A :: Y :: Γ)) (Z : sig.Ty) : Prop :=
  ∀ γ x w, w ∈ (hidden P).sat (γ, x) → ∃ z : (model N).ty Z,
    ∀ k ∉ supp ((γ, x), z) ∪ w.dom, ∃ y, k ∈ supp (𝔸 := N) y ∧ w ∈ P.sat ((γ, y), x)

/-- Only dangling pointers that no admissible witness supplies cost space. -/
def exceptions (P : Assn (model N) (A :: Y :: Γ)) (γ : (model N).env Γ)
    (x : (model N).ty A) (w : Heap N) : Finset N := by
  classical
  exact (externalNames γ x w).filter
    (fun k => ¬ ∃ y, k ∈ supp (𝔸 := N) y ∧ w ∈ P.sat ((γ, y), x))

/-- At any admitted input, some witness supplies a name outside the
entire input support. This implies availability of each such name. -/
def Outside (P : Assn (model N) (A :: Y :: Γ)) : Prop :=
  ∀ γ x w, w ∈ (hidden P).sat (γ, x) →
    ∃ y, w ∈ P.sat ((γ, y), x) ∧ ¬ supp (𝔸 := N) y ⊆ supp ((γ, x), w)

end SSA.WitnessPackets.Fresh
