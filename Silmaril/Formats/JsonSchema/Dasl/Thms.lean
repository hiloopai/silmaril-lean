module

public import Silmaril.Formats.JsonSchema.Dasl.Defs
public import Silmaril.Formats.JsonSchema.Thms
import Silmaril.Proofs.Formats.JsonSchema.Dasl

/-!
# JSON/DASL compatibility

`eval_ofJson` and `valid_dasl_iff_json`: read in the DASL data model, a JSON instance gets the
same verdict from every schema, at every fuel, as in the JSON data model. DASL is therefore a
conservative extension for schema validation: its extra atoms only matter to instances that
contain them, and to the non-JSON type names `bytes` and `cid-link`.

`ofDrisl_isSome`: every decoded DRISL value has an instance reading.
-/

@[expose] public section

namespace Silmaril.Formats.JsonSchema.Dasl

open Silmaril.Formats

variable {Link : Type} [DecidableEq Link] (regex : String → String → Option Bool)

theorem eval_ofJson (doc : Document) (n : Nat) (s : Schema) (v : Json) :
    eval (dialect (Link := Link) regex) doc n s (Inst.ofJson v) =
      eval (Dialect.json regex) doc n s v :=
  eval_map (embedsJson regex) doc n s v

theorem valid_dasl_iff_json (doc : Document) (v : Json) :
    Valid (dialect (Link := Link) regex) doc (Inst.ofJson v) ↔ Valid (Dialect.json regex) doc v :=
  valid_map_iff (embedsJson regex) doc v

theorem invalid_dasl_iff_json (doc : Document) (v : Json) :
    Invalid (dialect (Link := Link) regex) doc (Inst.ofJson v) ↔
      Invalid (Dialect.json regex) doc v :=
  invalid_map_iff (embedsJson regex) doc v

omit [DecidableEq Link] in
/-- The DASL atoms satisfy exactly their own type name and no JSON type name. -/
theorem hasType_link (cid : Link) (t : String) :
    (Inst.leaf (.link cid)).hasType (dialect regex) t = (t == "cid-link") := by
  simp only [Inst.hasType, dialect, List.contains, List.elem]
  cases t == _ <;> rfl

omit [DecidableEq Link] in
theorem hasType_bytes (b : List UInt8) (t : String) :
    (Inst.leaf (Atom.bytes b : Atom Link)).hasType (dialect regex) t = (t == "bytes") := by
  simp only [Inst.hasType, dialect, List.contains, List.elem]
  cases t == _ <;> rfl

omit [DecidableEq Link] in
theorem ofDrisl_isSome (value : Cbor.Drisl.Ordered Link) : (ofDrisl? value).isSome :=
  Proofs.Formats.JsonSchema.Dasl.ofRaw_isSome (fun _ => rfl) (fun _ => rfl) value

end Silmaril.Formats.JsonSchema.Dasl
