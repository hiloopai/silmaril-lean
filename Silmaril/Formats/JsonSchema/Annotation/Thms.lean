module

public import Silmaril.Formats.JsonSchema.Annotation.Defs
import Silmaril.Proofs.Formats.JsonSchema.Annotation

/-!
# The annotated semantics extends the assertion semantics

* `eval_le_evalA`: every verdict of `eval` is the verdict of `evalA` at the same fuel. In
  particular `Valid → ValidA` and `Invalid → InvalidA`: annotation collection never changes a
  verdict of the assertion fragment; it only decides more (`unevaluatedItems`,
  `unevaluatedProperties`, which `eval` leaves undecided).
* `evalA_mono`, `decidesA_unique`: more fuel never changes an annotated verdict, so no instance
  is both `ValidA` and `InvalidA`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonSchema.Annotation

open Silmaril.Formats.JsonSchema

variable {L : Type} [DecidableEq L]

theorem eval_le_evalA (D : Dialect L) (doc : Document) {n : Nat} {s : Schema} {v : Inst L}
    {b : Bool} (h : eval D doc n s v = some b) : (evalA D doc n s v).1 = some b :=
  Proofs.Formats.JsonSchema.Annotation.eval_le_evalA D doc n s v b h

theorem validA_of_valid {D : Dialect L} {doc : Document} {v : Inst L} (h : Valid D doc v) :
    ValidA D doc v :=
  let ⟨n, hn⟩ := h; ⟨n, eval_le_evalA D doc hn⟩

theorem invalidA_of_invalid {D : Dialect L} {doc : Document} {v : Inst L}
    (h : Invalid D doc v) : InvalidA D doc v :=
  let ⟨n, hn⟩ := h; ⟨n, eval_le_evalA D doc hn⟩

theorem evalA_mono (D : Dialect L) (doc : Document) {n m : Nat} (hnm : n ≤ m) {s : Schema}
    {v : Inst L} {b : Bool} (h : (evalA D doc n s v).1 = some b) :
    (evalA D doc m s v).1 = some b :=
  Proofs.Formats.JsonSchema.Annotation.evalA_mono D doc hnm h

theorem decidesA_unique (D : Dialect L) (doc : Document) {s : Schema} {v : Inst L} {b c : Bool}
    (hb : DecidesA D doc s v b) (hc : DecidesA D doc s v c) : b = c :=
  Proofs.Formats.JsonSchema.Annotation.decidesA_unique D doc hb hc

theorem not_validA_and_invalidA (D : Dialect L) (doc : Document) (v : Inst L) :
    ¬ (ValidA D doc v ∧ InvalidA D doc v) := fun ⟨hv, hi⟩ =>
  Bool.noConfusion (decidesA_unique D doc hv hi)

end Silmaril.Formats.JsonSchema.Annotation
