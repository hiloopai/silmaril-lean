module

public import Silmaril.Formats.Email.Mime.Entity.CanonicalText.Defs

@[expose] public section

namespace Silmaril.Proofs.Formats.Email.Mime.Entity.CanonicalText

open Silmaril.Formats.Email.Mime.Entity Silmaril.Formats.Email.Mime.Entity.CanonicalText
open Silmaril.Formats.Email.Mime.Transfer

theorem check_exact {q m p} : check q m p = true ↔ Represents q m p := by
  cases h : charset? q m with
  | none => simp [check, Represents, h]
  | some cs =>
    by_cases ha : cs = "us-ascii" <;>
      simp [check, Represents, LineBreaks, Repertoire, h, ha, List.all_eq_true]

theorem decode_leaf_exact {M : Type} {q : Profile} {r : Reader M} {ctx h w use p} :
    decodeLeaf? q r ctx h w = some (use, p) ↔
    Body r ctx h w (.leaf use p) ∧ Represents q (effectiveType ctx h) p := by
  constructor
  · intro result
    unfold decodeLeaf? at result
    split at result <;> try contradiction
    rename_i k u plan
    obtain ⟨bytes, ok, eq⟩ := Option.map_eq_some_iff.mp result
    cases eq
    obtain ⟨decoded, valid⟩ := Option.filter_eq_some_iff.mp ok
    exact ⟨.leaf plan (decode?_iff.mp decoded), check_exact.mp valid⟩
  · rintro ⟨body, valid⟩
    cases body with
    | leaf plan dec => simp [decodeLeaf?, plan, decode?_iff.mpr dec, check_exact.mpr valid]

end Silmaril.Proofs.Formats.Email.Mime.Entity.CanonicalText
