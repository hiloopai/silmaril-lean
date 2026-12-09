module

public import Silmaril.Formats.Cbor.Drisl.Events.Defs
import Silmaril.Proofs.Formats.Cbor.Drisl.Events

/-! Exact structural inverses for every number and link carrier. -/

public section

namespace Silmaril.Formats.Cbor.Drisl.Events

variable {N L : Type}

/-- Each grammar production describes exactly the emissions of its sort and arity. -/
theorem grammar_iff {i : JsonIx} {n : Nat} {es : List (Event N L)} :
    Grammar i n es ↔ ∃ t : Tree N L i, arity t = n ∧ emit t = es := by
  refine ⟨Silmaril.Proofs.Formats.Cbor.Drisl.Events.exists_of_grammar, ?_⟩
  rintro ⟨t, rfl, rfl⟩
  exact Silmaril.Proofs.Formats.Cbor.Drisl.Events.grammar_emit t

@[simp] theorem read_emit (t : Tree N L .val) : read? (emit t) = some t :=
  Silmaril.Proofs.Formats.Cbor.Drisl.Events.read_emit t

theorem read_eq_some_iff {es : List (Event N L)} {t : Tree N L .val} :
    read? es = some t ↔ emit t = es :=
  ⟨Silmaril.Proofs.Formats.Cbor.Drisl.Events.emit_of_read, fun h => h ▸ read_emit t⟩

/-- Counts, bracket matching, key/value alternation and a single root are exact. -/
theorem read_isSome_iff (es : List (Event N L)) :
    (read? es).isSome = true ↔ Grammar .val 1 es := by
  simp [grammar_iff, arity, Option.isSome_iff_exists, read_eq_some_iff]

theorem emit_injective : Function.Injective (emit (N := N) (L := L) (i := .val)) :=
  fun _ _ h => Option.some.inj ((read_emit _).symm.trans ((congrArg read? h).trans (read_emit _)))

end Silmaril.Formats.Cbor.Drisl.Events
