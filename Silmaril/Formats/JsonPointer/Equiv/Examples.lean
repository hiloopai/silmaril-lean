module

public import Silmaril.Formats.JsonPointer.Equiv.Thms

/-!
# User examples for `Silmaril.Formats.JsonPointer.Equiv`

Demonstrates:
* Opt-in `ScopedSetoid` (`≈`) notation without a conflicting global `Setoid OrderedJson`.
* `PointerQuotient` constructors (`mk`, `ofOrderedJsonBytes`) and lifted accessors
  (`kind`, `scalarObs`, `resolve`, `resolveStr`).
* Reusable congruence for pointer and raw-byte queries across reordered/re-escaped
  JSON documents.
* Concrete `iff`-equality on `CanonicalOrderedJson` (strictly sorted, duplicate-free keys).
* Explicit boundary counterexamples (root-only observation, array/object numeric labels,
  key order without canonical sorting, duplicates, and `Lean.Json` BST shape).
-/

@[expose] public section

namespace Silmaril.Formats.JsonPointer.Equiv.Examples

open Silmaril.Formats.JsonPointer
open scoped Silmaril.Formats.JsonPointer.Syntax
open scoped Silmaril.Formats.JsonPointer.ScopedSetoid

/-! ## 1. Opt-in `ScopedSetoid` (`≈`) and `PointerQuotient` equality -/

def docAB : OrderedJson := .object [("a", .number "1"), ("b", .number "2")]
def docBA : OrderedJson := .object [("b", .number "2"), ("a", .number "1")]

theorem docAB_equiv_docBA : docAB ≈ docBA :=
  dupFree_keyOrder_counterexample.2

theorem docAB_quot_eq_docBA : PointerQuotient.mk docAB = PointerQuotient.mk docBA :=
  (pointerQuotient_mk_eq_iff docAB docBA).mpr docAB_equiv_docBA

/-! ## 2. Quotient-lifted accessors and congruence -/

example : (PointerQuotient.mk docAB).kind = .object := rfl
example : (PointerQuotient.mk docAB).scalarObs = none := rfl

example :
    (PointerQuotient.mk docAB).resolve jptr"/a" =
      .ok (PointerQuotient.mk (.number "1")) := rfl

example :
    (PointerQuotient.mk docBA).resolve jptr"/a" =
      (PointerQuotient.mk docAB).resolve jptr"/a" := by
  rw [docAB_quot_eq_docBA]

example (ptrStr : String) :
    (resolveStr docAB ptrStr).map PointerQuotient.mk =
      (resolveStr docBA ptrStr).map PointerQuotient.mk :=
  pointerEquiv_congr_resolveStr_quot docAB_equiv_docBA ptrStr

/-! ## 3. Raw UTF-8 JSON byte-document quotient equality and congruence -/

def bytesDocA : ByteArray := Utf8.encode "{\"a/b\": 1, \"x\": [true, null]}"
def bytesDocB : ByteArray := Utf8.encode "{ \"x\" : [ true , null ] , \"a\\u002fb\" : 1 }"

theorem bytesDocs_equiv : DocumentBytesEquiv bytesDocA bytesDocB :=
  nonReflexiveByteDocs_witness.2.2

theorem bytesDocs_quot_eq :
    PointerQuotient.ofOrderedJsonBytes bytesDocA =
      PointerQuotient.ofOrderedJsonBytes bytesDocB := by
  have hA : parseOrderedJsonBytes bytesDocA =
      .ok (.object [("a/b", .number "1"), ("x", .array [.bool true, .null])]) := rfl
  have hB : parseOrderedJsonBytes bytesDocB =
      .ok (.object [("x", .array [.bool true, .null]), ("a/b", .number "1")]) := rfl
  exact pointerQuotient_ofOrderedJsonBytes_eq_of_equiv hA hB
    ((documentBytesEquiv_iff_pointerEquiv_of_parse hA hB).mp bytesDocs_equiv)

example (fragBytes : ByteArray) :
    DocumentObsEq
      (resolveOrderedJsonBytesWithUriFragmentBytes bytesDocA fragBytes)
      (resolveOrderedJsonBytesWithUriFragmentBytes bytesDocB fragBytes) :=
  documentBytesEquiv_congr_withUriFragmentBytes bytesDocs_equiv fragBytes

/-! ## 4. Concrete `iff`-equality on `CanonicalOrderedJson` -/

theorem docAB_isCanonical : docAB.IsCanonical := by
  refine .object ?_ ?_
  · refine .cons ?_ (.cons (fun _ h => by cases h) .nil)
    intro k' hk'
    simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hk'
    subst hk'
    exact List.Lex.rel (by decide)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact .number _

def canonAB : CanonicalOrderedJson := ⟨docAB, docAB_isCanonical⟩

example (y : CanonicalOrderedJson) : PointerEquiv canonAB.val y.val ↔ canonAB = y :=
  canonicalOrderedJson_pointerEquiv_iff_eq canonAB y

example (y : CanonicalOrderedJson) :
    PointerQuotient.mk canonAB.val = PointerQuotient.mk y.val ↔ canonAB = y :=
  canonicalOrderedJson_quotient_injective canonAB y

end Silmaril.Formats.JsonPointer.Equiv.Examples
