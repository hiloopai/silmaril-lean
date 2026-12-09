module

public import Silmaril.SSA.Isotope.LetCase.Ordered.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Defs

/-! # A type-preserving preorder on effectful primitives

`PSig K P src trg` is a signature of primitives `⟨k, p⟩`, one fibre `P k` for each
key `k : K`. Every primitive of the fibre has the type `src k → trg k`. Each
fibre carries a preorder. It need not be antisymmetric, so equivalent
primitives and cycles are allowed. A reflexive-transitive closure of
same-typed edges is one instance.

- `preTheory`: the native axioms `op ⟨k, p⟩ t ⊑ op ⟨k, q⟩ t` whenever `p ≤ q`,
  for every argument in every bound context.
- `preModel`: #6781's pending-request trace model, where a primitive answers
  with the own-labelled traces of **every** primitive below it, at the same
  operand. A trace reports a pending tag or a completed exchange with its
  reply.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Ordered.Preorder

open Silmaril.Isotope.LetCase.LocallyNameless (Tm TypedRelation)
open Structural.Finite.Stop (Val Obs Call pendingModel)
open Silmaril.Semantics.NondeterministicTrace (Tagged)

/-- Primitives `⟨k, p⟩`; every primitive of the fibre `k` has type `src k → trg k`. -/
structure PSig (K : Type) (P : K → Type) {α : Type} (src trg : K → Ty α) : Type where
  key : K
  prim : P key

variable {K : Type} {P : K → Type} {α : Type} {src trg : K → Ty α}

instance : HasTy (PSig K P src trg) (Ty α) where
  src f := src f.key
  trg f := trg f.key

variable [∀ k, Preorder (P k)]

/-- The primitive axioms `op ⟨k, p⟩ t ⊑ op ⟨k, q⟩ t` for `p ≤ q`. -/
def preTheory : TypedRelation Empty (PSig K P src trg) (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm Empty (PSig K P src trg) n), p ≤ q ∧
    a = .op ⟨k, p⟩ t ∧ b = .op ⟨k, q⟩ t

/-- A primitive answers with the own-labelled traces of every primitive below it. -/
def preModel : Isotope.Semantics.InstructionModel (Val α) (PSig K P src trg)
    (Obs α (PSig K P src trg)) where
  eval f x := Tagged.ofOutcomes
    (⋃ (p : P f.key) (_ : p ≤ f.prim),
      Tagged.outcomes (pendingModel.eval (⟨f.key, p⟩ : PSig K P src trg) x))

end Silmaril.Isotope.LetCase.Ordered.Preorder
