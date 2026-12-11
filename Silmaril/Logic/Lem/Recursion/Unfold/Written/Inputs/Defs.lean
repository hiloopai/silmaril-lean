module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Read
public import Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Read

/-! # Guarded assignments over varying imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs
open Core Elaboration Development Library.Lists Library.Structural
open Lem.Standard.Denotation.Whole (Meaning)

/-- The seeded table agrees with all traces. For the written equation
only the incoming cons needs a law in the lexical reduct. -/
def candidate (t : Surface.Target) : Meaning (Contract t) :=
  fun {w v} {e} {s d _} x N =>
    letI := N.types
    let M := N.terms.reduct e.hom
    Aligned t x ∧ ∃ (prior : List TypeCtor) (m : (Maybe.group prior).Realizes N.types)
      (c : v.frag.Const Unfoldr.scheme),
      v.lookup Unfoldr.key = some ⟨_, c⟩ ∧ Unfoldr.Law m (N.terms _ c) ∧
        ∀ {b}, d.val = .value (.recursive .all [b]) → ∀ h : Header w s b,
          (∀ σ, M _ h.sym σ = List.cons) → Guarded h m M (N.terms _ c)

def meaning (t : Surface.Target) : Meaning (contract t) :=
  Meaning.union (Source.Written.Inputs.meaning t) (candidate t)

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs
