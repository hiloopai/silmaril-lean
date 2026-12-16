module

public import Silmaril.SSA.AssertionSigma.Order.Thms
public import Silmaril.SSA.AssertionSigma.Iteration.Thms
public import Silmaril.SSA.Krishnaswami.Model.RelMonad.Part1.Thms

/-! # Observable predicates as an answer space (*SSA v2*, `lab-sigma.md` §§3–5) -/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma

open OmegaCompletePartialOrder

universe u
variable {X Y H : Type u}

/-- An answer in the chosen family of observable heap predicates. -/
abbrev Answer (A : Tests H) := {P // P ∈ A}

/-- Additional structure for unguarded iteration. A dominance alone need not have it. -/
class ChainClosed (A : Tests H) : Prop where
  empty_mem : ∅ ∈ A
  union_mem (c : Chain (Answer A)) : (⋃ n, (c n).val) ∈ A

namespace Answer

variable {A : Tests H} [ChainClosed A]

instance : OmegaCompletePartialOrder (Answer A) where
  ωSup c := ⟨⋃ n, (c n).val, ChainClosed.union_mem c⟩
  le_ωSup c i := Set.subset_iUnion (fun n => (c n).val) i
  ωSup_le _ _ h := Set.iUnion_subset h

instance : OrderBot (Answer A) where
  bot := ⟨∅, ChainClosed.empty_mem⟩
  bot_le _ := Set.empty_subset _

end Answer

/-- The exit tag is discrete. Each slice must be a permitted heap predicate. -/
def exitTests (X : Type u) (A : Tests H) : Tests (X × H) :=
  {Q | ∀ x, {h | (x, h) ∈ Q} ∈ A}

/-- Uncurry an exit continuation. -/
def post {A : Tests H} (k : X → Answer A) : Set (X × H) := {p | p.2 ∈ (k p.1).val}

/-- Turn the may interpretation into a function on the specified answers. -/
def act {A : Tests H} (r : H → Set (X × H)) (hr : Observable A (exitTests X A) r)
    (k : X → Answer A) : Answer A :=
  ⟨may r (post k), hr _ (fun x => (k x).property)⟩

/-- Transfer the final heap to the chosen exit or back edge. -/
def transitions (b : X → H → Set ((Y ⊕ X) × H)) (p : X × H) : Set ((Y × H) ⊕ (X × H)) :=
  {s | Sum.elim (fun q : Y × H => (Sum.inl q.1, q.2) ∈ b p.1 p.2)
    (fun q : X × H => (Sum.inr q.1, q.2) ∈ b p.1 p.2) s}

/-- Neel Krishnaswami's finite reachability relation, as outcome sets. -/
def runs (f : X → Set (Y ⊕ X)) : X → Set Y := fun x => {y | SSA.TypeModel.Reach f x y}

/-- The next-state predicate used in both readings of a loop. -/
def exits (Q : Set Y) (I : Set X) : Set (Y ⊕ X) := {z | Sum.elim (· ∈ Q) (· ∈ I) z}

end Silmaril.SSA.AssertionSigma
