module

public import Silmaril.Formats.JsonPointer.Equiv.Defs
import Silmaril.Proofs.Formats.JsonPointer.Equiv

/-!
# RFC 6901 observational equivalence, quotient congruence, and concrete `iff`-equality theorems

Public theorem header for `Silmaril.Formats.JsonPointer.Equiv`. Proofs live in
`Silmaril.Proofs.Formats.JsonPointer.Equiv`.

Covers:
1. **Quotient soundness/exactness** (`pointerQuotient_mk_eq_iff`,
   `pointerQuotient_mk_eq_iff_extEq`, `pointerQuotient_ofOrderedJsonBytes_eq_of_equiv`).
2. **Reusable congruence for pointer and byte queries**:
   `pointerEquiv_congr_resolve_ok`, `pointerEquiv_congr_resolve_error`,
   `pointerEquiv_congr_resolve_quot`, `pointerEquiv_congr_resolveStr_quot`,
   `pointerEquiv_congr_resolveUriFragment_quot`, `pointerEquiv_congr_resolveJsonString_quot`,
   `documentBytesEquiv_iff_pointerEquiv_of_parse`, and
   `documentBytesEquiv_congr_with{Pointer,UriFragment,JsonString}Bytes`.
3. **Substantive `iff`-equality on `CanonicalOrderedJson`** (strictly sorted,
   duplicate-free object keys):
   `orderedJson_pointerEquiv_iff_eq_of_isCanonical`,
   `canonicalOrderedJson_pointerEquiv_iff_eq`,
   `canonicalOrderedJson_quotient_injective`, and a concrete
   `ExtensionalJsonCarrier CanonicalOrderedJson OrderedScalar` (`canonicalOrderedJsonCarrier`)
   with `canonicalOrderedJson_carrier_iff_eq`.
4. **Non-triviality and boundary counterexamples**:
   `root_obs_does_not_determine_containers`, `array_vs_object_numeric_keys_distinct`,
   `dupFree_keyOrder_counterexample`, and `leanJson_treeShape_counterexample`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonPointer

/-! ## Quotient laws and reusable congruence -/

/-- Two `OrderedJson` values denote the same `PointerQuotient` iff they are `PointerEquiv`. -/
theorem pointerQuotient_mk_eq_iff (d₁ d₂ : OrderedJson) :
    PointerQuotient.mk d₁ = PointerQuotient.mk d₂ ↔ PointerEquiv d₁ d₂ :=
  Proofs.Formats.JsonPointer.Equiv.pointerQuotient_mk_eq_iff d₁ d₂

/-- Two `OrderedJson` values denote the same `PointerQuotient` iff they are `OrderedJson.ExtEq`. -/
theorem pointerQuotient_mk_eq_iff_extEq (d₁ d₂ : OrderedJson) :
    PointerQuotient.mk d₁ = PointerQuotient.mk d₂ ↔ OrderedJson.ExtEq d₁ d₂ :=
  Proofs.Formats.JsonPointer.Equiv.pointerQuotient_mk_eq_iff_extEq d₁ d₂

/-- Congruence for successful `resolve`: equivalent documents resolve to equivalent sub-documents. -/
theorem pointerEquiv_congr_resolve_ok {d₁ d₂ v₁ v₂ : OrderedJson} {ptr : JsonPointer}
    (h : PointerEquiv d₁ d₂)
    (h₁ : resolve d₁ ptr = .ok v₁)
    (h₂ : resolve d₂ ptr = .ok v₂) :
    PointerEquiv v₁ v₂ :=
  Proofs.Formats.JsonPointer.Equiv.pointerEquiv_congr_resolve_ok h h₁ h₂

/-- Congruence for `resolve` errors: equivalent documents fail with the exact same `ResolveError`. -/
theorem pointerEquiv_congr_resolve_error {d₁ d₂ : OrderedJson} {ptr : JsonPointer}
    (h : PointerEquiv d₁ d₂) (e : ResolveError) :
    resolve d₁ ptr = .error e ↔ resolve d₂ ptr = .error e :=
  Proofs.Formats.JsonPointer.Equiv.pointerEquiv_congr_resolve_error h e

/-- Congruence for `resolve` lifted to `PointerQuotient`. -/
theorem pointerEquiv_congr_resolve_quot {d₁ d₂ : OrderedJson}
    (h : PointerEquiv d₁ d₂) (ptr : JsonPointer) :
    (resolve d₁ ptr).map PointerQuotient.mk = (resolve d₂ ptr).map PointerQuotient.mk :=
  Proofs.Formats.JsonPointer.Equiv.pointerEquiv_congr_resolve_quot h ptr

/-- Congruence for `resolveStr` lifted to `PointerQuotient`. -/
theorem pointerEquiv_congr_resolveStr_quot {d₁ d₂ : OrderedJson}
    (h : PointerEquiv d₁ d₂) (ptrStr : String) :
    (resolveStr d₁ ptrStr).map PointerQuotient.mk =
      (resolveStr d₂ ptrStr).map PointerQuotient.mk :=
  Proofs.Formats.JsonPointer.Equiv.pointerEquiv_congr_resolveStr_quot h ptrStr

/-- Congruence for `resolveUriFragment` lifted to `PointerQuotient`. -/
theorem pointerEquiv_congr_resolveUriFragment_quot {d₁ d₂ : OrderedJson}
    (h : PointerEquiv d₁ d₂) (frag : String) :
    (resolveUriFragment d₁ frag).map PointerQuotient.mk =
      (resolveUriFragment d₂ frag).map PointerQuotient.mk :=
  Proofs.Formats.JsonPointer.Equiv.pointerEquiv_congr_resolveUriFragment_quot h frag

/-- Congruence for `resolveJsonString` lifted to `PointerQuotient`. -/
theorem pointerEquiv_congr_resolveJsonString_quot {d₁ d₂ : OrderedJson}
    (h : PointerEquiv d₁ d₂) (jsonStr : String) :
    (resolveJsonString d₁ jsonStr).map PointerQuotient.mk =
      (resolveJsonString d₂ jsonStr).map PointerQuotient.mk :=
  Proofs.Formats.JsonPointer.Equiv.pointerEquiv_congr_resolveJsonString_quot h jsonStr

/-- Two parsed UTF-8 JSON byte documents are `DocumentBytesEquiv` iff their parsed
`OrderedJson` trees are `PointerEquiv`. -/
theorem documentBytesEquiv_iff_pointerEquiv_of_parse {b₁ b₂ : ByteArray} {d₁ d₂ : OrderedJson}
    (h₁ : parseOrderedJsonBytes b₁ = .ok d₁)
    (h₂ : parseOrderedJsonBytes b₂ = .ok d₂) :
    DocumentBytesEquiv b₁ b₂ ↔ PointerEquiv d₁ d₂ :=
  Proofs.Formats.JsonPointer.Equiv.documentBytesEquiv_iff_pointerEquiv_of_parse h₁ h₂

/-- Byte documents parsing to `PointerEquiv` trees map to literally equal `PointerQuotient`s. -/
theorem pointerQuotient_ofOrderedJsonBytes_eq_of_equiv {b₁ b₂ : ByteArray} {d₁ d₂ : OrderedJson}
    (h₁ : parseOrderedJsonBytes b₁ = .ok d₁)
    (h₂ : parseOrderedJsonBytes b₂ = .ok d₂)
    (heq : PointerEquiv d₁ d₂) :
    PointerQuotient.ofOrderedJsonBytes b₁ = PointerQuotient.ofOrderedJsonBytes b₂ :=
  Proofs.Formats.JsonPointer.Equiv.pointerQuotient_ofOrderedJsonBytes_eq_of_equiv h₁ h₂ heq

/-- Reusable congruence for raw plain pointer bytes under `DocumentBytesEquiv`. -/
theorem documentBytesEquiv_congr_withPointerBytes {b₁ b₂ : ByteArray}
    (h : DocumentBytesEquiv b₁ b₂) (ptrBytes : ByteArray) :
    DocumentObsEq
      (resolveOrderedJsonBytesWithPointerBytes b₁ ptrBytes)
      (resolveOrderedJsonBytesWithPointerBytes b₂ ptrBytes) :=
  Proofs.Formats.JsonPointer.Equiv.documentBytesEquiv_congr_withPointerBytes h ptrBytes

/-- Reusable congruence for raw URI fragment bytes under `DocumentBytesEquiv`. -/
theorem documentBytesEquiv_congr_withUriFragmentBytes {b₁ b₂ : ByteArray}
    (h : DocumentBytesEquiv b₁ b₂) (fragBytes : ByteArray) :
    DocumentObsEq
      (resolveOrderedJsonBytesWithUriFragmentBytes b₁ fragBytes)
      (resolveOrderedJsonBytesWithUriFragmentBytes b₂ fragBytes) :=
  Proofs.Formats.JsonPointer.Equiv.documentBytesEquiv_congr_withUriFragmentBytes h fragBytes

/-- Reusable congruence for raw JSON string pointer bytes under `DocumentBytesEquiv`. -/
theorem documentBytesEquiv_congr_withJsonStringBytes {b₁ b₂ : ByteArray}
    (h : DocumentBytesEquiv b₁ b₂) (jsonStrBytes : ByteArray) :
    DocumentObsEq
      (resolveOrderedJsonBytesWithJsonStringBytes b₁ jsonStrBytes)
      (resolveOrderedJsonBytesWithJsonStringBytes b₂ jsonStrBytes) :=
  Proofs.Formats.JsonPointer.Equiv.documentBytesEquiv_congr_withJsonStringBytes h jsonStrBytes

/-! ## Substantive `iff`-equality on `CanonicalOrderedJson` -/

/-- On canonical `OrderedJson` documents (strictly sorted, duplicate-free object keys),
RFC 6901 observational equivalence coincides with literal equality. -/
theorem orderedJson_pointerEquiv_iff_eq_of_isCanonical {d₁ d₂ : OrderedJson}
    (hc₁ : d₁.IsCanonical) (hc₂ : d₂.IsCanonical) :
    PointerEquiv d₁ d₂ ↔ d₁ = d₂ :=
  Proofs.Formats.JsonPointer.Equiv.orderedJson_pointerEquiv_iff_eq_of_isCanonical hc₁ hc₂

/-- On the subtype `CanonicalOrderedJson`, `PointerEquiv` is ordinary equality. -/
theorem canonicalOrderedJson_pointerEquiv_iff_eq (x y : CanonicalOrderedJson) :
    PointerEquiv x.val y.val ↔ x = y :=
  Proofs.Formats.JsonPointer.Equiv.canonicalOrderedJson_pointerEquiv_iff_eq x y

/-- The quotient projection `PointerQuotient.mk` is injective on `CanonicalOrderedJson`. -/
theorem canonicalOrderedJson_quotient_injective (x y : CanonicalOrderedJson) :
    PointerQuotient.mk x.val = PointerQuotient.mk y.val ↔ x = y :=
  Proofs.Formats.JsonPointer.Equiv.canonicalOrderedJson_quotient_injective x y

/-- Concrete `ExtensionalJsonCarrier` witness for `CanonicalOrderedJson`, proving that
`CarrierPointerEquiv` coincides with ordinary equality on `CanonicalOrderedJson`. -/
theorem canonicalOrderedJson_extensional_carrier :
    ∃ C : ExtensionalJsonCarrier CanonicalOrderedJson OrderedScalar,
      (∀ x, C.scalarObs x = x.val.scalarObs) ∧
      (∀ x y, CarrierPointerEquiv C x y ↔ x = y) :=
  ⟨Proofs.Formats.JsonPointer.Equiv.canonicalOrderedJsonCarrier,
   fun _ => rfl,
   Proofs.Formats.JsonPointer.Equiv.canonicalOrderedJson_carrier_iff_eq⟩

/-! ## Non-triviality and boundary counterexamples -/

/-- Empty-pointer (`JsonPointer.root`) observation alone does NOT determine containers:
`{"a": 1}` and `{"b": 2}` agree at `JsonPointer.root` yet are not `PointerEquiv`. -/
theorem root_obs_does_not_determine_containers :
    let d₁ : OrderedJson := .object [("a", .number "1")]
    let d₂ : OrderedJson := .object [("b", .number "2")]
    ObsResultEq (resolve d₁ JsonPointer.root) (resolve d₂ JsonPointer.root) ∧
    ¬ PointerEquiv d₁ d₂ :=
  Proofs.Formats.JsonPointer.Equiv.root_obs_does_not_determine_containers

/-- Array vs. object numeric-label ambiguity: `["a", "b"]` and `{"0": "a", "1": "b"}`
agree on tokens `"0"` and `"1"`, yet are not `PointerEquiv` (they differ on `kind`,
the `"-"` token, `"01"`, and `"2"`). -/
theorem array_vs_object_numeric_keys_distinct :
    let arrDoc : OrderedJson := .array [.str "a", .str "b"]
    let objDoc : OrderedJson := .object [("0", .str "a"), ("1", .str "b")]
    ObsResultEq (resolve arrDoc (JsonPointer.ofTokens ["0"]))
      (resolve objDoc (JsonPointer.ofTokens ["0"])) ∧
    ObsResultEq (resolve arrDoc (JsonPointer.ofTokens ["1"]))
      (resolve objDoc (JsonPointer.ofTokens ["1"])) ∧
    resolve arrDoc (JsonPointer.ofTokens ["-"]) = .error (.afterLastArrayElement 0) ∧
    resolve objDoc (JsonPointer.ofTokens ["-"]) = .error (.missingMember 0 "-") ∧
    resolve arrDoc (JsonPointer.ofTokens ["01"]) =
      .error (.invalidArrayIndex 0 "01" .leadingZero) ∧
    resolve objDoc (JsonPointer.ofTokens ["01"]) = .error (.missingMember 0 "01") ∧
    ¬ PointerEquiv arrDoc objDoc :=
  Proofs.Formats.JsonPointer.Equiv.array_vs_object_numeric_keys_distinct

/-- Duplicate-free objects without canonical key order do NOT collapse `PointerEquiv` to
literal equality. -/
theorem dupFree_keyOrder_counterexample :
    let d₁ : OrderedJson := .object [("a", .number "1"), ("b", .number "2")]
    let d₂ : OrderedJson := .object [("b", .number "2"), ("a", .number "1")]
    d₁ ≠ d₂ ∧ PointerEquiv d₁ d₂ :=
  Proofs.Formats.JsonPointer.Equiv.dupFree_keyOrder_counterexample

/-- `Lean.Json` BST-shape counterexample: two `Lean.Json.obj` values built by inserting
`("a", 1)` and `("b", 2)` in opposite orders have identical `JsonPointerView.view` (same
sorted `toList`) and identical `resolve` on every non-root `JsonPointer`, yet are NOT
literally equal as `Lean.Json` terms because `Std.TreeMap.Raw` retains different BST roots. -/
theorem leanJson_treeShape_counterexample :
    let m₁ : Lean.Json := Lean.Json.obj <|
      Std.TreeMap.Raw.ofList [("a", Lean.Json.num 1), ("b", Lean.Json.num 2)] compare
    let m₂ : Lean.Json := Lean.Json.obj <|
      Std.TreeMap.Raw.ofList [("b", Lean.Json.num 2), ("a", Lean.Json.num 1)] compare
    m₁ ≠ m₂ ∧
    JsonPointerView.view m₁ = JsonPointerView.view m₂ ∧
    ∀ ptr : JsonPointer, ptr ≠ JsonPointer.root → resolve m₁ ptr = resolve m₂ ptr :=
  Proofs.Formats.JsonPointer.Equiv.leanJson_treeShape_counterexample

end Silmaril.Formats.JsonPointer
