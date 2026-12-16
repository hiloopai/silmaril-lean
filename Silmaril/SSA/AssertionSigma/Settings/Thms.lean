module

public import Silmaril.SSA.AssertionSigma.Settings.Defs
import Silmaril.Proofs.SSA.AssertionSigma.Settings

/-! # Exact observational orders for upper, nominal and semidecidable tests -/

public section

namespace Silmaril.SSA.AssertionSigma

open scoped Pointwise
open _root_.SSA.Nom

variable {X Y Atom : Type*} {r s : X → Set Y} {P : Set X}

/-- The observational hull is downward closure. -/
theorem mem_hull_upper [Preorder Y] {K : Set Y} {y : Y} :
    y ∈ hull (upper Y) K ↔ ∃ z ∈ K, y ≤ z :=
  Proofs.mem_hull_upper

theorem refines_upper [Preorder Y] :
    Refines (upper Y) P r s ↔ ∀ x ∈ P, ∀ y ∈ r x, ∃ z ∈ s x, y ≤ z :=
  Proofs.refines_upper

/-- Extension-closed tests still separate all deterministic partial outcomes. -/
theorem agrees_upper_graph [PartialOrder Y] {f g : X → Option Y} :
    Agrees (upper Y) P (graph f) (graph g) ↔ ∀ x ∈ P, f x = g x :=
  Proofs.agrees_upper_graph

/-- A prefix that can extend the state and a region monotone in that
order suffice for the leak inequation. Allocation must actually be possible. -/
theorem extend_prefix [Preorder X] [Preorder Y] (k : X → Set X)
    (live : ∀ x ∈ P, ∃ z ∈ k x, x ≤ z) (locality : Observable (upper X) (upper Y) r) :
    Refines (upper Y) P r (seq k r) :=
  Proofs.extend_prefix k live locality

/-- Even the *same* two truth values fail to yield partial-map
representation on an infinite poset with all upper tests. -/
theorem atInfinity_counterexample :
    PreservesUnions (upper ℕ) atInfinity ∧ PreservesInter (upper ℕ) atInfinity ∧
      ¬ ∃ f : Unit → Option ℕ, Represents (upper ℕ) atInfinity (graph f) :=
  Proofs.atInfinity_counterexample

theorem supported_singleton [Nominal Atom Y] (y : Y) : {y} ∈ nominal Atom Y :=
  Proofs.supported_singleton y

/-- Quantifying over arbitrary finite supports does not hide particular addresses. -/
theorem agrees_nominal [Nominal Atom Y] :
    Agrees (nominal Atom Y) P r s ↔ ∀ x ∈ P, r x = s x :=
  Proofs.agrees_nominal

/-- With a *fixed* support, permutations fixing that support are invisible. -/
theorem supported_rename [MulAction (FinPerm Atom) Y] (S : Set Atom)
    (π : FinPerm Atom) (fixes : ∀ a ∈ S, π a = a) :
    Agrees (supported S) P r (fun x => π • r x) :=
  Proofs.supported_rename S π fixes

theorem enumerable_singleton [Primcodable Y] (y : Y) : {y} ∈ enumerable Y :=
  Proofs.enumerable_singleton y

theorem agrees_enumerable [Primcodable Y] :
    Agrees (enumerable Y) P r s ↔ ∀ x ∈ P, r x = s x :=
  Proofs.agrees_enumerable

/-- Even the complement of one semidecidable test can fail semidecidability. -/
theorem enumerable_not_complemented :
    ∃ Q ∈ enumerable Nat.Partrec.Code, Qᶜ ∉ enumerable Nat.Partrec.Code :=
  Proofs.enumerable_not_complemented

/-- External countability alone does not give an effective index for a family. -/
theorem enumerable_not_countably_closed :
    ∃ S ⊆ enumerable Nat.Partrec.Code, S.Countable ∧ ⋃₀ S ∉ enumerable Nat.Partrec.Code :=
  Proofs.enumerable_not_countably_closed

/-- In §8's nominal poset, a fixed support permits both renaming unknown
names and extension of the renamed observation. -/
theorem mem_hull_supported_upper [Preorder Y] [MulAction (FinPerm Atom) Y]
    (mono : ∀ π : FinPerm Atom, Monotone (fun y : Y => π • y)) (S : Set Atom)
    {K : Set Y} {y : Y} :
    y ∈ hull (supported S ∩ upper Y) K ↔
      ∃ z ∈ K, ∃ π : FinPerm Atom, (∀ a ∈ S, π a = a) ∧ π • y ≤ z :=
  Proofs.mem_hull_supported_upper mono S

/-- If support varies freely, the nominal restriction adds no
identifications beyond the order, even for nondeterminism. -/
theorem hull_nominal_upper [Preorder Y] [Nominal Atom Y]
    (mono : ∀ π : FinPerm Atom, Monotone (fun y : Y => π • y)) (K : Set Y) :
    hull (nominal Atom Y ∩ upper Y) K = hull (upper Y) K :=
  Proofs.hull_nominal_upper mono K

end Silmaril.SSA.AssertionSigma
