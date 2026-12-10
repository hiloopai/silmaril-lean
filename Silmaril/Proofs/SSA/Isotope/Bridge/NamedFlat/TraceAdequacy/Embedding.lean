module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.TraceAdequacy.Defs

public section
namespace Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy.Proofs

open Silmaril.Elgot Silmaril.Semantics.NondeterministicTrace Normalization

universe u
variable {A B S W : Type u} {M : Type u → Type u} [Monad M] [Iterate M]

/-- Map polymorphic failure at the empty result type, where the target
has only one possible computation, then use absorption to change type. -/
theorem bad (zero : Failure M) (e : Embedding M (May S)) :
    e.map (zero.bad : M A) = stuck := by
  let k : PEmpty.{u + 1} → M A := PEmpty.elim
  have empty : e.map (zero.bad : M PEmpty.{u + 1}) = stuck := by
    apply StateT.ext
    intro s
    apply Nondet.ext
    rintro ⟨x, _⟩
    exact PEmpty.elim x
  rw [← zero.bind_eq k, e.map_bind, empty, stuck_bind]

variable [Monoid W]

theorem empty_bind (k : A → Finite W B) :
    (Finite.ofOutcomes ∅ >>= k) = Finite.ofOutcomes ∅ := by
  apply Finite.outcomes_injective
  ext ⟨b, w⟩
  simp only [Finite.mem_bind, Finite.outcomes_ofOutcomes, Set.mem_empty_iff_false,
    false_and, exists_false]

theorem writer_returns (p : Finite W A) (s : W) (a : A) (t : W) :
    returns (Silmaril.Elgot.WriterT.stateEmbedding.map p) s a t ↔
      ∃ w, (a, w) ∈ p.outcomes ∧ s * w = t := by
  change (a, t) ∈ (p.run >>= fun x => pure (x.1, s * x.2)).run ↔ _
  rw [Nondet.mem_bind_iff]
  simp only [Nondet.mem_pure_iff]
  constructor
  · rintro ⟨⟨b, w⟩, hb, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨w, hb, rfl⟩
  · rintro ⟨w, h, rfl⟩
    exact ⟨(a, w), h, rfl⟩

end Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy.Proofs
