module

public import Silmaril.Formats.JsonPointer.Defs
public import Silmaril.Formats.JsonPointer.Obs
import Silmaril.Proofs.Formats.JsonPointer.Laws

/-!
# RFC 6901 JSON Pointer correctness and observational extensionality theorems

Public theorem header for `Silmaril.Formats.JsonPointer`. Proofs live in
`Silmaril.Proofs.Formats.JsonPointer.Laws`.

Covers:
1. **Syntax round-trip laws**: `unescapeToken_escapeToken`, `parse_render`,
   `render_injective`, `parse_eq_ok_root_iff`, and canonical decimal array-index
   round-trip `parseArrayToken_natToArrayToken`.
2. **Step-offset shifting**: `shiftResolveError_inj`, `resolveStep_shift`,
   `resolveAux_shift`.
3. **Observational extensionality**:
   * Full biconditional for `OrderedJson` (`orderedJson_extEq_iff_pointerObsEq`).
   * Raw UTF-8 JSON byte-document observational extensionality
     (`orderedJsonBytes_pointerObsEq_iff` and plain/URI-fragment/JSON-string byte
     variants).
   * Generic `ExtensionalJsonCarrier` extensionality with explicit carrier
     hypotheses (`carrier_extensional_of_pointerObsEq`).
   * Non-reflexive byte-document witness (`nonReflexiveByteDocs_distinct_bytes`,
     `nonReflexiveByteDocs_distinct_ast`, `nonReflexiveByteDocs_obsEq`) and
     duplicate-key unobservability counterexample (`duplicateKey_values_unobservable`).
-/

@[expose] public section

namespace Silmaril.Formats.JsonPointer

universe u v

/-! ## Syntax round-trip theorems -/

/-- Unescaping an escaped RFC 6901 reference token recovers the original token. -/
theorem unescapeToken_escapeToken (tok : String) :
    unescapeToken (escapeToken tok) = .ok tok :=
  Proofs.Formats.JsonPointer.Laws.unescapeToken_escapeToken tok

/-- Parsing a canonically rendered RFC 6901 JSON Pointer recovers the pointer. -/
theorem parse_render (ptr : JsonPointer) :
    parse (render ptr) = .ok ptr :=
  Proofs.Formats.JsonPointer.Laws.parse_render ptr

/-- Canonical RFC 6901 rendering is injective. -/
theorem render_injective {p q : JsonPointer} (h : render p = render q) : p = q :=
  Proofs.Formats.JsonPointer.Laws.render_injective h

/-- The empty string `""` is the unique plain RFC 6901 string that parses to `JsonPointer.root`. -/
theorem parse_eq_ok_root_iff (s : String) :
    parse s = .ok JsonPointer.root ↔ s = "" :=
  Proofs.Formats.JsonPointer.Laws.parse_eq_ok_root_iff s

/-! ## Step-offset shifting theorems -/

/-- Shifting `step` in `resolveAux` commutes with `shiftResolveError`. -/
theorem resolveAux_shift {V : Type u} [JsonPointerView V]
    (toks : List String) (step δ : Nat) (v : V) :
    resolveAux (step + δ) v toks =
      (resolveAux step v toks).mapError (shiftResolveError δ) :=
  Proofs.Formats.JsonPointer.Laws.resolveAux_shift toks step δ v

/-! ## Observational extensionality for `OrderedJson` and byte documents -/

/-- Reflexivity of `OrderedJson.ExtEq`. -/
theorem orderedJson_extEq_refl (d : OrderedJson) : OrderedJson.ExtEq d d :=
  Proofs.Formats.JsonPointer.Laws.orderedJson_extEq_refl d

/-- Structural equivalence up to object key order implies identical RFC 6901 pointer
observations on every `JsonPointer`. -/
theorem orderedJson_extEq_imp_pointerObsEq {d₁ d₂ : OrderedJson}
    (h : OrderedJson.ExtEq d₁ d₂) : PointerObsEq d₁ d₂ :=
  Proofs.Formats.JsonPointer.Laws.orderedJson_extEq_imp_pointerObsEq h

/-- Conversely, identical RFC 6901 pointer observations on every `JsonPointer` imply
`OrderedJson.ExtEq`. -/
theorem orderedJson_pointerObsEq_imp_extEq {d₁ d₂ : OrderedJson}
    (h : PointerObsEq d₁ d₂) : OrderedJson.ExtEq d₁ d₂ :=
  Proofs.Formats.JsonPointer.Laws.orderedJson_pointerObsEq_imp_extEq h

/-- Full biconditional: two `OrderedJson` documents are `ExtEq` iff they agree on all
RFC 6901 JSON Pointers. -/
theorem orderedJson_extEq_iff_pointerObsEq (d₁ d₂ : OrderedJson) :
    OrderedJson.ExtEq d₁ d₂ ↔ PointerObsEq d₁ d₂ :=
  Proofs.Formats.JsonPointer.Laws.orderedJson_extEq_iff_pointerObsEq d₁ d₂

/-- Raw UTF-8 JSON byte-document observational extensionality: two parsed `OrderedJson`
byte documents are `ExtEq` iff `resolveOrderedJsonBytes` yields observationally equivalent
results on every `JsonPointer`. -/
theorem orderedJsonBytes_pointerObsEq_iff {b₁ b₂ : ByteArray} {d₁ d₂ : OrderedJson}
    (h₁ : parseOrderedJsonBytes b₁ = .ok d₁)
    (h₂ : parseOrderedJsonBytes b₂ = .ok d₂) :
    OrderedJson.ExtEq d₁ d₂ ↔
      ∀ ptr : JsonPointer,
        DocumentObsEq (resolveOrderedJsonBytes b₁ ptr) (resolveOrderedJsonBytes b₂ ptr) :=
  Proofs.Formats.JsonPointer.Laws.orderedJsonBytes_pointerObsEq_iff h₁ h₂

/-- Observational extensionality lifted to raw plain pointer bytes (`parseBytes`). -/
theorem orderedJsonBytes_withPointerBytes_obsEq {b₁ b₂ : ByteArray} {d₁ d₂ : OrderedJson}
    (h₁ : parseOrderedJsonBytes b₁ = .ok d₁)
    (h₂ : parseOrderedJsonBytes b₂ = .ok d₂)
    (hext : OrderedJson.ExtEq d₁ d₂) (ptrBytes : ByteArray) :
    DocumentObsEq
      (resolveOrderedJsonBytesWithPointerBytes b₁ ptrBytes)
      (resolveOrderedJsonBytesWithPointerBytes b₂ ptrBytes) :=
  Proofs.Formats.JsonPointer.Laws.orderedJsonBytes_withPointerBytes_obsEq h₁ h₂ hext ptrBytes

/-- Observational extensionality lifted to raw URI fragment bytes (`parseUriFragmentBytes`). -/
theorem orderedJsonBytes_withUriFragmentBytes_obsEq {b₁ b₂ : ByteArray} {d₁ d₂ : OrderedJson}
    (h₁ : parseOrderedJsonBytes b₁ = .ok d₁)
    (h₂ : parseOrderedJsonBytes b₂ = .ok d₂)
    (hext : OrderedJson.ExtEq d₁ d₂) (fragBytes : ByteArray) :
    DocumentObsEq
      (resolveOrderedJsonBytesWithUriFragmentBytes b₁ fragBytes)
      (resolveOrderedJsonBytesWithUriFragmentBytes b₂ fragBytes) :=
  Proofs.Formats.JsonPointer.Laws.orderedJsonBytes_withUriFragmentBytes_obsEq h₁ h₂ hext fragBytes

/-- Observational extensionality lifted to raw JSON string pointer bytes (`parseJsonStringBytes`). -/
theorem orderedJsonBytes_withJsonStringBytes_obsEq {b₁ b₂ : ByteArray} {d₁ d₂ : OrderedJson}
    (h₁ : parseOrderedJsonBytes b₁ = .ok d₁)
    (h₂ : parseOrderedJsonBytes b₂ = .ok d₂)
    (hext : OrderedJson.ExtEq d₁ d₂) (jsonStrBytes : ByteArray) :
    DocumentObsEq
      (resolveOrderedJsonBytesWithJsonStringBytes b₁ jsonStrBytes)
      (resolveOrderedJsonBytesWithJsonStringBytes b₂ jsonStrBytes) :=
  Proofs.Formats.JsonPointer.Laws.orderedJsonBytes_withJsonStringBytes_obsEq h₁ h₂ hext jsonStrBytes

/-! ## Generic carrier observational extensionality -/

/-- For any `JsonPointerView V` satisfying the explicit `ExtensionalJsonCarrier V S`
hypotheses, pointer-level observational equivalence implies literal equality `v₁ = v₂`. -/
theorem carrier_extensional_of_pointerObsEq {V : Type u} {S : Type v} [JsonPointerView V]
    (C : ExtensionalJsonCarrier V S) {v₁ v₂ : V}
    (h : CarrierPointerObsEq C v₁ v₂) : v₁ = v₂ :=
  Proofs.Formats.JsonPointer.Laws.carrier_extensional_of_pointerObsEq C h

/-! ## Non-reflexive witness and duplicate-key necessity counterexample -/

/-- Non-reflexive byte-document witness: two distinct UTF-8 JSON documents with different
whitespace, key order, and string escapes (`"a/b"` vs `"a\u002fb"`) produce distinct
`OrderedJson` ASTs yet identical RFC 6901 observations on every `JsonPointer`. -/
theorem nonReflexiveByteDocs_witness :
    let b₁ := Utf8.encode "{\"a/b\": 1, \"x\": [true, null]}"
    let b₂ := Utf8.encode "{ \"x\" : [ true , null ] , \"a\\u002fb\" : 1 }"
    b₁ ≠ b₂ ∧
    parseOrderedJsonBytes b₁ ≠ parseOrderedJsonBytes b₂ ∧
    ∀ ptr : JsonPointer,
      DocumentObsEq (resolveOrderedJsonBytes b₁ ptr) (resolveOrderedJsonBytes b₂ ptr) :=
  ⟨Proofs.Formats.JsonPointer.Laws.nonReflexiveByteDocs_distinct_bytes,
   Proofs.Formats.JsonPointer.Laws.nonReflexiveByteDocs_distinct_ast,
   Proofs.Formats.JsonPointer.Laws.nonReflexiveByteDocs_obsEq⟩

/-- Counterexample showing necessity of the duplicate-free object hypothesis for literal
equality: two objects with distinct values under the same duplicate key `"a"` are
indistinguishable by all RFC 6901 JSON Pointers. -/
theorem duplicateKey_values_unobservable :
    let dupA : OrderedJson := .object [("a", .number "1"), ("a", .number "2")]
    let dupB : OrderedJson := .object [("a", .number "3"), ("a", .number "4")]
    dupA ≠ dupB ∧ PointerObsEq dupA dupB :=
  Proofs.Formats.JsonPointer.Laws.duplicateKey_values_unobservable

end Silmaril.Formats.JsonPointer
