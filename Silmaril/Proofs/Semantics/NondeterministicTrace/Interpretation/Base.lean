module

public import Silmaril.Semantics.NondeterministicTrace.Interpretation.Defs

public section
namespace Silmaril.Semantics.NondeterministicTrace.TraceView.Proofs

open Silmaril.Elgot
universe u
variable {A B : Type u}

theorem part_iter (f : A → Part (B ⊕ A)) (a : A) :
    (ofPart (iter f a)).outcomes = Finite.outcomes (iter (fun x => ofPart (f x)) a) := by
  ext ⟨b, w⟩
  rw [Finite.mem_iter]
  change b ∈ iter f a ↔ _
  rw [Silmaril.Elgot.Part.mem_iter_iff]
  constructor
  · intro h
    induction h with
    | done hb => exact .done hb
    | more hn _ ih => exact .more (u := w) hn ih
  · intro h
    induction h with
    | done hb => exact .done hb
    | more hn _ ih => exact .more hn ih

theorem set_iter (f : A → SetM (B ⊕ A)) (a : A) :
    (ofSet (iter f a)).outcomes = Finite.outcomes (iter (fun x => ofSet (f x)) a) := by
  ext ⟨b, w⟩
  rw [Finite.mem_iter]
  change b ∈ (iter f a).run ↔ _
  rw [Nondet.mem_iter_iff]
  constructor
  · intro h
    induction h with
    | done hb => exact .done hb
    | more hn _ ih => exact .more (u := w) hn ih
  · intro h
    induction h with
    | done hb => exact .done hb
    | more hn _ ih => exact .more hn ih

end Silmaril.Semantics.NondeterministicTrace.TraceView.Proofs
