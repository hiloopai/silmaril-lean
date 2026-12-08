module

public import Silmaril.Formats.JsonQuery.Category.Thms
public import Silmaril.Formats.JsonQuery.Thms

/-!
# Checked examples for `Silmaril.Formats.JsonQuery.Category`

Queries are RFC 6901 pointers and observations are
`Except JsonPointer.ResolveError Json.Tree.Rfc`, shared by every object.

* Variants: `rfcPointer` (ASTs are `Json.Tree.Rfc`) and `wirePointer` (ASTs are
  `JsonWire.Ast JsonWire.Decimal`, answers translated by `wireAstToTree`), isomorphic via
  `wireRfcIso`.
* Formats: `wireFormat` and `rfcFormat` decode RFC 8259 bytes; `wireTextFormat` decodes
  `String`s by UTF-8 encoding them (`JsonFormat.comap`), with a morphism into `wireFormat`.
* Failures: malformed bytes decode to `none` and stay `none` across morphisms; a query-time
  RFC 6901 error is a `some (.error _)` observation; and a decoder that never fails
  (`lenientFormat`) admits no morphism into `wireFormat` over the identity on bytes.
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.Category.Examples

open CategoryTheory
open Silmaril.Formats
open Silmaril.Formats.JsonQuery

/-- RFC 6901 pointers, the shared query type. -/
abbrev PointerQ : Type := JsonPointer.JsonPointer

/-- RFC 6901 results over order- and duplicate-preserving trees, the shared observations. -/
abbrev PointerO : Type := Except JsonPointer.ResolveError Json.Tree.Rfc

/-! ## Variants -/

/-- RFC 6901 over `Json.Tree.Rfc`. -/
abbrev rfcPointer : JsonVariant PointerQ PointerO := ⟨Json.Tree.Rfc, JsonPointer.resolve⟩

/-- RFC 6901 over `JsonWire.Ast`, observed through the lossless conversion to trees. -/
abbrev wirePointer : JsonVariant PointerQ PointerO :=
  ⟨JsonWire.Ast JsonWire.Decimal, fun a p => (JsonPointer.resolve a p).map wireAstToTree⟩

def wireToRfc : wirePointer ⟶ rfcPointer :=
  ⟨wireAstToTree, fun a p => resolve_wireAstToTree a p⟩

def rfcToWire : rfcPointer ⟶ wirePointer :=
  ⟨treeToWireAst, fun (t : Json.Tree.Rfc) p => by
    change (JsonPointer.resolve (treeToWireAst t) p).map wireAstToTree = JsonPointer.resolve t p
    rw [← resolve_wireAstToTree, wireAstToTree_treeToWireAst]⟩

/-- The two pointer variants are isomorphic. -/
def wireRfcIso : wirePointer ≅ rfcPointer where
  hom := wireToRfc
  inv := rfcToWire
  hom_inv_id := JsonVariant.hom_ext (funext treeToWireAst_wireAstToTree)
  inv_hom_id := JsonVariant.hom_ext (funext wireAstToTree_treeToWireAst)

/-! ## Formats -/

/-- RFC 8259 bytes decoded to `JsonWire.Ast`; `JsonDocError` details are forgotten. -/
abbrev wireFormat : JsonFormat PointerQ PointerO :=
  ⟨Bytes, wirePointer, fun b => (parseWireBytes b).toOption⟩

/-- RFC 8259 bytes decoded to `Json.Tree.Rfc`. -/
abbrev rfcFormat : JsonFormat PointerQ PointerO :=
  ⟨Bytes, rfcPointer, fun b => (parseRfcBytes b).toOption⟩

/-- JSON text, decoded by UTF-8 encoding it and decoding the bytes. -/
abbrev wireTextFormat : JsonFormat PointerQ PointerO :=
  wireFormat.comap (fun s : String => (⟨s.toUTF8⟩ : Bytes))

def textToWire : wireTextFormat ⟶ wireFormat := wireFormat.comapHom _

/-- `wireFormat` with its ASTs translated to trees. -/
def wireToRfcFormat : wireFormat ⟶ wireFormat.map wireToRfc := wireFormat.mapHom wireToRfc

/-! ## Checked queries -/

def sampleText : String := "{\"z\":1,\"a/b\":[10,20,30],\"empty\":null}"
def sampleBytes : Bytes := ⟨sampleText.toUTF8⟩
def badBytes : Bytes := ⟨"{\"unterminated\":".toUTF8⟩

def slashPtr : PointerQ := ⟨["a/b", "2"]⟩
def missingPtr : PointerQ := ⟨["missing"]⟩

def rfcNum (n : Nat) : Json.Tree.Rfc := .scalar (some (.number ⟨false, n, 0⟩))

example : wireFormat.query sampleBytes slashPtr = some (.ok (rfcNum 30)) := by cbv
example : rfcFormat.query sampleBytes slashPtr = some (.ok (rfcNum 30)) := by cbv
example : wireTextFormat.query sampleText slashPtr = some (.ok (rfcNum 30)) := by cbv

/-- A query-time error is an observation, not a decode failure. -/
example : wireFormat.query sampleBytes missingPtr = some (.error (.missingMember 0 "missing")) := by
  cbv

/-- The decoding square of `wireFormat` and `rfcFormat` holds on the sample bytes. -/
example : rfcFormat.decode sampleBytes = (wireFormat.decode sampleBytes).map wireToRfc.onAst := by
  cbv

/-- Induced commutation, instantiated: text and byte interpreters agree. -/
example (s : String) :
    wireFormat.interpret (textToWire.onBytes s) = wireTextFormat.interpret s :=
  textToWire.interpret_onBytes s

/-! ## Failure cases -/

theorem wireFormat_decode_badBytes : wireFormat.decode badBytes = none := by cbv
example : rfcFormat.decode badBytes = none := by cbv
example : wireFormat.interpret badBytes = none :=
  (wireFormat.interpret_eq_none_iff _).2 wireFormat_decode_badBytes

/-- Failure is preserved along a format morphism. -/
example : (wireFormat.map wireToRfc).decode (wireToRfcFormat.onBytes badBytes) = none :=
  (wireToRfcFormat.decode_eq_none_iff badBytes).2 wireFormat_decode_badBytes

/-- A decoder that never fails: malformed input becomes JSON `null`. -/
abbrev lenientFormat : JsonFormat PointerQ PointerO :=
  ⟨Bytes, wirePointer, fun b => some ((parseWireBytes b).toOption.getD (.scalar none))⟩

/-- No morphism `lenientFormat ⟶ wireFormat` is the identity on bytes: its square would
turn `wireFormat`'s failure on `badBytes` into a success. -/
theorem no_identity_on_bytes_hom_lenient_to_wire :
    ¬ ∃ f : lenientFormat ⟶ wireFormat, ∀ b, f.onBytes b = b := by
  rintro ⟨f, hf⟩
  have h := (f.decode_onBytes badBytes).symm.trans
    ((congrArg wireFormat.decode (hf badBytes)).trans wireFormat_decode_badBytes)
  cases h

end Silmaril.Formats.JsonQuery.Category.Examples
