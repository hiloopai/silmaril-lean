module

public import Silmaril.SSA.SafeTransfer.Examples.Defs
import Silmaril.Proofs.SSA.SafeTransfer.Examples.Locks
import Silmaril.Proofs.SSA.SafeTransfer.Examples.Draws

/-!
# K3 examples and counterexamples on Neel Krishnaswami's safety judgments

The counterexamples concern total transfer without progress and the loss of
a formula witness on shrinking the known set. See the [guide](../README.md).
-/

public section

namespace SSA.Machine.SafeTransfer.Examples

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The example uses an equivariant machine over the cancellative map algebra (`FMap.w1`). -/
theorem machine_equivariant : (machine 𝔸).Equivariant :=
  Proofs.machine_equivariant

omit [Infinite 𝔸] in
/-- The allocating tree does not contain an atom. -/
theorem lockTree_supported (D : Finset 𝔸) : Supports (↑D : Set 𝔸) (lockTree 𝔸) :=
  Proofs.lockTree_supported D

/-- Even the empty set supports the postcondition. -/
theorem otherName_supported (D : Finset 𝔸) : Supports (↑D : Set 𝔸) (otherName 𝔸) :=
  Proofs.otherName_supported D

/-- A singleton of known names suffices, even for the least relation. -/
theorem lock_with_extra_name (a : 𝔸) (tot : Prop) :
    (machine 𝔸).SafeTot tot (emptySem 𝔸) (fun _ => 0) (fun _ _ => otherName 𝔸)
      (fun _ _ => ∅) {a} (lockTree 𝔸) emp ⊤ ∅ :=
  Proofs.lock_with_extra_name a tot

/-- With empty knowledge even the greatest relation fails, in either mode. -/
theorem lock_without_extra_name (tot : Prop) :
    ¬ (machine 𝔸).SafeT tot (emptySem 𝔸) (fun _ => 0) (fun _ _ => otherName 𝔸)
      (fun _ _ => ∅) ∅ (lockTree 𝔸) emp ⊤ ∅ :=
  Proofs.lock_without_extra_name tot

/-- The name-forgetting counterexample has equivariant formula meanings. -/
theorem emptySem_equivariant (π : FinPerm 𝔸) (φ : 𝔸 ⊕ Unit)
    (p : Part 𝔸 (World 𝔸) (𝔸 ⊕ Unit)) (hp : p ∈ emptySem 𝔸 φ) :
    π • p ∈ emptySem 𝔸 (π • φ) :=
  Proofs.emptySem_equivariant π φ p hp

/-- The counterexample cannot be repaired simply by adding a closed formula. -/
theorem closed_formula : supp (𝔸 := 𝔸) (Sum.inr () : 𝔸 ⊕ Unit) = ∅ :=
  Proofs.closed_formula

/-- Deposit an owned, named handle in a lock and drop arbitrary extra knowledge s. -/
theorem lock_forget (a : 𝔸) (s : Finset 𝔸) :
    (machine 𝔸).SafeTot True (handleSem 𝔸) (fun _ => 0)
      (namesPostT fun _ => lockPost 𝔸 a) (namesStopT fun _ => ∅)
      {a} (lockTree 𝔸) (hdl (World 𝔸) a a) ⊤ ∅ :=
  Proofs.lock_forget a s

/-- Rename the handle and the formula stored in the returned cell. -/
theorem lock_rename (π : FinPerm 𝔸) (a : 𝔸) (E : Finset 𝔸) (ha : a ∈ E) :
    (machine 𝔸).SafeTot True (handleSem 𝔸) (fun _ => 0) (fun _ _ => lockPost 𝔸 (π a))
      (fun _ _ => ∅) (E.map π.toEmbedding) (lockTree 𝔸) (hdl (World 𝔸) (π a) (π a)) ⊤ ∅ :=
  Proofs.lock_rename π a E ha

/-- A level-one thread may join this level-zero handle. -/
theorem join_at_level_zero (a : 𝔸) :
    (machine 𝔸).SafeTot True (emptySem 𝔸) (levelAt 𝔸 a) (fun _ _ => Set.univ)
      (fun _ _ => ∅) {a} (joinTree 𝔸 a) (hdl (World 𝔸) a (.inl a)) 1 ∅ :=
  Proofs.join_at_level_zero a

/-- Fixing a name-sensitive level map can invalidate K3h, for any target posts. -/
theorem same_level_map_fails (π : FinPerm 𝔸) (a : 𝔸) (ha : π a ≠ a)
    {Q : PostT 𝔸 (World 𝔸) (𝔸 ⊕ Unit) Unit} {Sp : PostP 𝔸 (World 𝔸) (𝔸 ⊕ Unit)} :
    ¬ (machine 𝔸).SafeTot True (emptySem 𝔸) (levelAt 𝔸 a) Q Sp
      (({a} : Finset 𝔸).map π.toEmbedding) (π • joinTree 𝔸 a)
      (π • hdl (World 𝔸) a (Sum.inl a : 𝔸 ⊕ Unit)) 1 ∅ :=
  Proofs.same_level_map_fails π a ha

/-- Transporting the level map with the formulas restores safety. -/
theorem rename_level_map (π : FinPerm 𝔸) (a : 𝔸) :
    (machine 𝔸).SafeTot True (emptySem 𝔸) (fun φ => levelAt 𝔸 a (π⁻¹ • φ))
      (permutePost π (fun _ _ => Set.univ)) (permutePost π (fun _ _ => ∅))
      (({a} : Finset 𝔸).map π.toEmbedding) (π • joinTree 𝔸 a)
      (π • hdl (World 𝔸) a (Sum.inl a : 𝔸 ⊕ Unit)) 1 ∅ :=
  Proofs.rename_level_map π a

/-- The step always has outcomes. -/
theorem draw_enabled (a : (sig 𝔸).Act) (w : World 𝔸) :
    (machine 𝔸).step a w ≠ none ∧ (machine 𝔸).step a w ≠ some ∅ :=
  Proofs.draw_enabled a w

/-- Two nondeterministic draws in arbitrary frames, preserving tokens and lockset. -/
theorem twice_total (D : Finset 𝔸) (h : World 𝔸) (τ : Tok 𝔸 𝔸)
    (Sp : PostP 𝔸 (World 𝔸) 𝔸) (m : WithTop ℕ) (O : Finset ℕ) :
    (machine 𝔸).SafeTot True (handleSem 𝔸) (fun _ => 0)
      (framedPost (observed 𝔸 h) τ O) Sp D (Tree.thr (twice 𝔸)) (h, τ) m O :=
  Proofs.twice_total D h τ Sp m O

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The divergent example always has another drawing node. -/
theorem spin_unfold : spin 𝔸 = Tree.node (draw 𝔸) (fun _ => spin 𝔸) :=
  Proofs.spin_unfold

/-- An always-enabled infinite base tree is safe for every postcondition. -/
theorem spin_safe (D : Finset 𝔸) (h : World 𝔸) (Q : Finset 𝔸 → Set (𝔸 × World 𝔸)) :
    (machine 𝔸).Safe {emp} D (spin 𝔸) h Q :=
  Proofs.spin_safe D h Q

/-- A single repeating framed step prevents safety in the least relation. -/
theorem spin_not_total (a : 𝔸) {Q : PostT 𝔸 (World 𝔸) 𝔸 𝔸}
    {Sp : PostP 𝔸 (World 𝔸) 𝔸} :
    ¬ (machine 𝔸).SafeTot True (handleSem 𝔸) (fun _ => 0) Q Sp {a} (Tree.thr (spin 𝔸))
      emp ⊤ ∅ :=
  Proofs.spin_not_total a

/-- All formulas in the counterexample denote the same precise assertion. -/
theorem emptySem_precise (φ : 𝔸 ⊕ Unit) : Precise (emptySem 𝔸) φ :=
  fun _ _ _ h h' _ _ => Eq.trans h (Eq.symm h')

/-- Unrestricted K3i fails for partial safety on a tree and posts supported by ∅. -/
theorem forget_partial_false (a : 𝔸) :
    (machine 𝔸).SafeT False (emptySem 𝔸) (fun _ => 0) (fun _ _ => otherName 𝔸)
      (fun _ _ => ∅) {a} (lockTree 𝔸) emp ⊤ ∅ ∧
    ¬ (machine 𝔸).SafeT False (emptySem 𝔸) (fun _ => 0) (fun _ _ => otherName 𝔸)
      (fun _ _ => ∅) ∅ (lockTree 𝔸) emp ⊤ ∅ :=
  ⟨(lock_with_extra_name a False).safeT, lock_without_extra_name False⟩

/-- The same obstruction in total mode, even without strengthening either exit. -/
theorem forget_total_false (a : 𝔸) :
    (machine 𝔸).SafeTot True (emptySem 𝔸) (fun _ => 0) (fun _ _ => otherName 𝔸)
      (fun _ _ => ∅) {a} (lockTree 𝔸) emp ⊤ ∅ ∧
    ¬ (machine 𝔸).SafeTot True (emptySem 𝔸) (fun _ => 0) (fun _ _ => otherName 𝔸)
      (fun _ _ => ∅) ∅ (lockTree 𝔸) emp ⊤ ∅ :=
  ⟨lock_with_extra_name a True, fun hs => lock_without_extra_name True hs.safeT⟩

end SSA.Machine.SafeTransfer.Examples
