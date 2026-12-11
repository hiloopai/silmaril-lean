module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Image.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Preservation.Defs

@[expose] public section

/-! # Field evidence for Wax's production plain WAT

The WAT source elaborator first guesses an identifier context from hints. It
then recomputes that context from the declarations and type uses it finds.
The passes may differ. Only the second pass has to reproduce its own context.
-/

namespace Silmaril.Wasm.Wax.Full.PlainReadback

open Silmaril Wasm Wasm.Text.Core Wasm.Binaryen.Toolkit.Wat
open Formats.SExpEncoding

open Formats.SExpEncoding.Wat in
/-- Token-by-token spelling evidence for the output language. The local
checks concern one run, literal, quoted identifier or annotation at a time.
No lexer run on the document and no external recursion budget are required.
Comments are unnecessary for the production printer. -/
inductive Spelling : Chars → List Tok → Prop where
  | nil : Spelling [] []
  | space {c cs ts} : IsSpaceChar c → Spelling cs ts → Spelling (c :: cs) ts
  | left {cs ts} : cs.head? ≠ some ';' → cs.head? ≠ some '@' →
      Spelling cs ts → Spelling ('(' :: cs) (.lp :: ts)
  | right {cs ts} : Spelling cs ts → Spelling (')' :: cs) (.rp :: ts)
  | word {c cs tail rest ts} : IsIdChar c → ¬ (c = '$' ∧ cs.head? = some '"') →
      idRun cs = (tail, rest) → followAtomB .core3 false rest = true →
      Spelling rest ts → Spelling (c :: cs) (.atom (classify (c :: tail)) :: ts)
  | str {cs body bs rest ts} : fullStrBody? cs = some (body, bs, rest) →
      bs.length < 2 ^ 32 → followAtomB .core3 true rest = true →
      Spelling rest ts → Spelling ('"' :: cs) (.atom (.str bs) :: ts)
  | quoted {cs ts} {q : QuotedIdTail cs} : cs.head? = some '"' →
      quotedIdTail? cs = some q → followAtomB .core3 false q.rest = true →
      Spelling q.rest ts → Spelling ('$' :: cs) (.atom (.id q.name) :: ts)
  | annotation {cs ts} {a : AnnotationTail cs} : cs.head? = some '@' →
      annotationTail? cs = some a → Spelling a.rest ts → Spelling ('(' :: cs) ts

/-- One obligation per field, in the *whole* module's context. This allows
forward references, inline exports and fields contributing multiple declarations. -/
def Pass (I : IdCtx) (fs : List SExp) (os : List FieldOut) : Prop :=
  List.Forall₂ (fun f o => (Source.field? I f).map Subtype.val = some o) fs os

/-- The context used for the first pass, including inferred function types. -/
def provisional (fs : List SExp) : IdCtx :=
  let hints := fs.map (Source.fieldHintAt { types := fs.flatMap Source.rawTypeNames })
  let J := IdCtx.concat (hints.map Prod.fst)
  J ++ implicitCtx (implicitTypes J.typedefs (hints.flatMap Prod.snd))

def inferred (os : List FieldOut) : List Wasm.FuncType :=
  implicitTypes (IdCtx.concat (os.map (·.2.1))).typedefs (os.flatMap (·.2.2))

def context (os : List FieldOut) : IdCtx :=
  IdCtx.concat (os.map (·.2.1)) ++ implicitCtx (inferred os)

/-- Resolve self-references in field order before separating the Core sections. -/
def assemble (os : List FieldOut) : Wasm.Module :=
  build (resolve (os.flatMap Prod.fst)) (inferred os)

/-- The envelope check only selects the fields (bare or wrapped). Neither
whole-module parser nor the Core result occurs in these obligations. -/
structure Fields (x : SExp) (fs : List SExp) (first final : List FieldOut) : Prop where
  envelope : (Source.moduleFields? x).map Subtype.val = some fs
  initial : Pass (provisional fs) fs first
  refined : Pass (context first) fs final
  fixed : context first = context final
  valid : (context first).Ok
  ordered : Source.orderedAfter false (final.flatMap Prod.fst) = true
  starts : startCount (final.flatMap Prod.fst) ≤ 1

/-- A document with a field derivation. The Core module is computed from
declarations. There is no assumption about the result of reading the document. -/
def Elaborates (x : SExp) (m : Wasm.Module) : Prop :=
  ∃ fs first final, Fields x fs first final ∧ assemble final = m

/-- Match the rendering of a lowered module against a binary payload by
embedding the assembled fields with the table layout. This uses only lexical
reading of the printed text and individual field elaboration. -/
def Matches (t : Target.Text.Module) (payload : Target.Module) : Prop :=
  ∃ s x fs first final l, Wat.renderModule .plain t = .ok s ∧
    Wat.coreReading s = some x ∧ Fields x fs first final ∧
    Bridge.toTargetModule (assemble final) l = .ok payload

end Silmaril.Wasm.Wax.Full.PlainReadback
