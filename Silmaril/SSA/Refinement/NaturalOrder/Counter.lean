module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Formulas
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Necessary
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Sufficient
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Shares

/-! The invariant side of Neel Krishnaswami's *ssa-v2*, concurrent
invariant safety §1.3, N8. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.NaturalOrder.N8

open Nom SepAlg
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l a : A} {R : Std.Fml A}
  {P : Finset A → Set (Val A × Resources A)} {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

/-- A standard formula accepting a singleton cell fixes its value or
admits the entire wildcard at that address. -/
theorem singleton_or_wildcard {x : Val A} (hx : part l x ∈ sem R) :
    sem R = {part l x} ∨ sem R = sem (occupied l) :=
  Proofs.singleton_or_wildcard hx

/-- Any standard formula accepting two distinct values at a singleton
denotes exactly the wildcard cell, including name-valued cells. -/
theorem wildcard {x y : Val A} (hne : x ≠ y)
    (hx : part l x ∈ sem R) (hy : part l y ∈ sem R) : sem R = sem (occupied l) :=
  Proofs.wildcard hne hx hy

/-- The child must return just its share. Its safety forces closure of the
lock invariant under the update, independently of the parent's exit. -/
theorem closed {v : Val A}
    (hs : (M).SafeDRev sem (fun _ => ∅) (fun _ => sem (half a R)) D (increment l a) (share a R))
    (hv : part l v ∈ sem R) : part l (next v) ∈ sem R :=
  Proofs.closed hs hv

/-- Destroy tests every singleton in the lock invariant. Each such exit
must satisfy the post at some knowledge set, possibly different per value. -/
theorem necessary (hs : (M).SafeDRev sem P Sp D (program l R) (part l (.num 0))) :
    (∀ n : ℕ, part l (.num n) ∈ sem R) ∧
    (∀ v, part l v ∈ sem R → ∃ K, (v, part l v) ∈ P K) :=
  Proofs.necessary hs

theorem invariant_eq (hs : (M).SafeDRev sem P Sp D (program l R) (part l (.num 0))) :
    sem R = sem (occupied l) :=
  wildcard (fun h => Nat.zero_ne_one (Val.num.inj h)) ((necessary hs).1 0) ((necessary hs).1 1)

theorem all_exits (hs : (M).SafeDRev sem P Sp D (program l R) (part l (.num 0))) (v : Val A) :
    ∃ K, (v, part l v) ∈ P K :=
  (necessary hs).2 v ((invariant_eq hs).symm ▸ ⟨v, rfl⟩)

/-- Sharp partial safety criterion for a named address and a supported lock
formula. The two children receive and return half shares of this lock. -/
theorem safe_iff {Q : Set (Val A × Resources A)} (hl : l ∈ D) (hR : Supports (↑D : Set A) R) :
    (M).SafeDRev sem (fun _ => Q) (fun _ => ∅) D (program l R) (part l (.num 0)) ↔
      sem R = sem (occupied l) ∧ ∀ v, (v, part l v) ∈ Q :=
  ⟨fun h => ⟨invariant_eq h, fun v => (all_exits h v).choose_spec⟩,
    fun h => Proofs.sufficient hl hR h.1 h.2⟩

theorem safe (hl : l ∈ D) :
    (M).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (wide l) (part l (.num 0)) :=
  (safe_iff hl (fun _ h => congrArg occupied (h l hl))).mpr ⟨rfl, fun _ => trivial⟩

/-- Even the post excluding only the numeral just above a proposed bound
is impossible, whatever the replacement standard lock formula. -/
theorem no_bound (n : ℕ) :
    ¬ (M).SafeDRev sem (fun _ => {z | z.1 ≠ .num (n+1)}) Sp D (program l R) (part l (.num 0)) :=
  fun h => (all_exits h (.num (n+1))).choose_spec rfl

end SSA.Refinement.NaturalOrder.N8
