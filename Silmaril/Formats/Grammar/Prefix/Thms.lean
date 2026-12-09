module

public import Silmaril.Formats.Grammar.Prefix.Defs
import Silmaril.Proofs.Formats.Grammar.Prefix

public section

namespace Silmaril.Formats.Grammar.Prefix

open Tokenization (Bytes)

universe u v

variable {α : Type u} {β : Type v} {p : Parser α} {P : Spec α}

theorem literal_models (spelling : Bytes) : Models (literal spelling) (Spec.literal spelling) :=
  Proofs.Formats.Grammar.Prefix.literal_models spelling

theorem satisfy_models (test : UInt8 → Bool) :
    Models (satisfy test) (Spec.satisfy fun b => test b = true) :=
  Proofs.Formats.Grammar.Prefix.satisfy_models test

theorem oneOf_models (bytes : Bytes) :
    Models (oneOf bytes) (Spec.satisfy fun b => b ∈ bytes) := by
  simpa only [oneOf, List.contains_iff_mem] using satisfy_models bytes.contains

theorem noneOf_models (bytes : Bytes) :
    Models (noneOf bytes) (Spec.satisfy fun b => b ∉ bytes) := by
  simpa only [noneOf, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] using
    satisfy_models (fun b => !bytes.contains b)

theorem take_models (n : Nat) : Models (take n) (Spec.take n) :=
  Proofs.Formats.Grammar.Prefix.take_models n

theorem bind_models {next : α → Parser β} {Q : α → Spec β} (hp : Models p P)
    (hn : ∀ a, Models (next a) (Q a)) : Models (bind p next) (Spec.bind P Q) :=
  Proofs.Formats.Grammar.Prefix.bind_models hp hn

theorem failure_iff (hp : Models p P) (input : Bytes) :
    p input = none ↔ ∀ value rest, ¬ P input value rest :=
  Proofs.Formats.Grammar.Prefix.failure_iff hp input

theorem orElse_models {q : Unit → Parser α} {Q : Spec α} (hp : Models p P)
    (hq : Models (q ()) Q) : Models (orElse p q) (Spec.orElse P Q) :=
  Proofs.Formats.Grammar.Prefix.orElse_models hp hq

theorem many_models (hp : Models p P) : Models (many p) (Spec.Many P) :=
  Proofs.Formats.Grammar.Prefix.many_models hp

/-- A successful observation gives an exact input split at the reported byte offset. -/
theorem observe_iff (hp : Models p P) (input : Bytes) (result : Observation α) :
    observe p input = some result ↔
      P input result.value result.rest ∧
        ∃ consumed, input = consumed ++ result.rest ∧ result.stop = consumed.length :=
  Proofs.Formats.Grammar.Prefix.observe_iff hp input result

end Silmaril.Formats.Grammar.Prefix
