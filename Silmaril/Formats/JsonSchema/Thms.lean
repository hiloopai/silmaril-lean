module

public import Silmaril.Formats.JsonSchema.Defs
import Silmaril.Proofs.Formats.JsonSchema.Eval
import Silmaril.Proofs.Formats.JsonSchema.Map

/-!
# JSON Schema slice: fuel, determinism and change of data model

* `eval_mono`: a verdict reached with some fuel is kept with more fuel, so `Decides` is a
  partial function (`decides_unique`) and no instance is both `Valid` and `Invalid`.
* `early_sound`, `early_total`, `evalStrict_le_eval`: short-circuiting decides a keyword only
  when every completion of its unknown answers gives that verdict, and `eval` decides
  everything eager evaluation decides, with the same verdict.
* `eval_map`: evaluation commutes with any atom embedding `f` that is injective and preserves
  leaf types and the regular-expression oracle (`Dialect.Embeds`). Schemas are JSON documents,
  so the same schema is evaluated on both sides. `valid_map_iff` and `invalid_map_iff` are the
  consequences for validity; `Dasl.Thms` instantiates them with JSON inside DASL.
-/

@[expose] public section

namespace Silmaril.Formats.JsonSchema

variable {L : Type} [DecidableEq L]

theorem eval_mono (D : Dialect L) (doc : Document) {n m : Nat} (hnm : n ≤ m) {s : Schema}
    {v : Inst L} {b : Bool} (h : eval D doc n s v = some b) : eval D doc m s v = some b :=
  Proofs.Formats.JsonSchema.eval_mono D doc hnm h

theorem decides_unique (D : Dialect L) (doc : Document) {s : Schema} {v : Inst L} {b c : Bool}
    (hb : Decides D doc s v b) (hc : Decides D doc s v c) : b = c :=
  Proofs.Formats.JsonSchema.decides_unique D doc hb hc

theorem not_valid_and_invalid (D : Dialect L) (doc : Document) (v : Inst L) :
    ¬ (Valid D doc v ∧ Invalid D doc v) := fun ⟨hv, hi⟩ =>
  Bool.noConfusion (decides_unique D doc hv hi)

/-- An early verdict is the total verdict of every completion of the unknown answers, so
short-circuiting never decides a keyword differently from answering all of its queries. -/
theorem early_sound {v : Verdict} {xs : List (Option Bool)} {b : Bool} (h : v.early xs = some b)
    {bs : List Bool} (hc : Verdict.Completes xs bs) : v.total bs = b :=
  Proofs.Formats.JsonSchema.early_sound h (Proofs.Formats.JsonSchema.pw_of_completes hc)

theorem early_total (v : Verdict) (bs : List Bool) : v.early (bs.map some) = some (v.total bs) :=
  Proofs.Formats.JsonSchema.early_total v bs

/-- `eval` extends eager evaluation: whatever `evalStrict` decides, `eval` decides the same way
at the same fuel. -/
theorem evalStrict_le_eval (D : Dialect L) (doc : Document) {n : Nat} {s : Schema} {v : Inst L}
    {b : Bool} (h : evalStrict D doc n s v = some b) : eval D doc n s v = some b :=
  Proofs.Formats.JsonSchema.evalStrict_le_eval D doc n s v b h

/-- A checker verdict is the semantics: `validate` is sound for both verdicts. -/
theorem validate_sound (D : Dialect L) (doc : Document) {fuel : Nat} {v : Inst L} {b : Bool}
    (h : validate D doc fuel v = some b) : Decides D doc doc.root v b := ⟨fuel, h⟩

section Map
variable {A B : Type} [DecidableEq A] [DecidableEq B] {D₁ : Dialect A} {D₂ : Dialect B}
  {f : A → B}

theorem eval_map (h : D₁.Embeds D₂ f) (doc : Document) (n : Nat) (s : Schema) (v : Inst A) :
    eval D₂ doc n s (v.map f) = eval D₁ doc n s v :=
  Proofs.Formats.JsonSchema.eval_map h doc n s v

theorem decides_map_iff (h : D₁.Embeds D₂ f) (doc : Document) (s : Schema) (v : Inst A)
    (b : Bool) : Decides D₂ doc s (v.map f) b ↔ Decides D₁ doc s v b := by
  simp [Decides, eval_map h]

theorem valid_map_iff (h : D₁.Embeds D₂ f) (doc : Document) (v : Inst A) :
    Valid D₂ doc (v.map f) ↔ Valid D₁ doc v := decides_map_iff h doc doc.root v true

theorem invalid_map_iff (h : D₁.Embeds D₂ f) (doc : Document) (v : Inst A) :
    Invalid D₂ doc (v.map f) ↔ Invalid D₁ doc v := decides_map_iff h doc doc.root v false

end Map

end Silmaril.Formats.JsonSchema
