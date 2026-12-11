module

public import Silmaril.Calculi.ForspSyntax.Eval
public import Silmaril.Calculi.ForspTyped.Defs

/-! # Certificates and annotations for the reference Forsp text checker -/

@[expose] public section
namespace Silmaril.Calculi.ForspCheck

open Forsp.Reference
open ForspTyped

/-- Zero-based instruction indices, outermost first. Each quotation,
fetch or binding counts once. Enter a thunk by extending its path. -/
abbrev Path := List Nat

inductive Hint where
  | thunk (input : Shape)
  | literal (type : Ty)
  deriving Repr

/-- Every supplied hint must be used exactly once. -/
abbrev Hints := List (Path × Hint)

inductive Error where
  | read (error : ForspSyntax.ReadError)
  | improperCode (path : Path)
  | missingQuote (path : Path)
  | badLiteral (path : Path)
  | reservedName (path : Path) (name : String)
  | unknownName (path : Path) (name : String)
  | badStack (path : Path) (word : String) (actual : Shape)
  | callShape (path : Path) (name : String) (expected actual : Shape)
  | badHint (path : Path)
  | unusedHint (path : Path)
  | erasureMismatch
  deriving Repr

/-- A derivation with synthesized output bindings and stack shape. -/
structure Block (Γ : Ctx) (s : Shape) where
  bindings : Ctx
  shape : Shape
  code : Code Γ s bindings shape

/-- Successful elaboration includes a proof about the original object.
Only pair occurrence labels can differ in the erased source. -/
structure Checked (Γ : Ctx) (s : Shape) (body : Value) extends Block Γ s where
  erases : Relabel code.erase body

/-- The parser proof accounts for the whole file, including trailing input. -/
structure CheckedFile (text : String) (macros : ForspSyntax.Macros) where
  body : Value
  input : List Value
  source : ForspSyntax.readText { macros } ForspSyntax.reference text = .ok (body :: input)
  program : Checked [] .nil body

variable {text : String} {macros : ForspSyntax.Macros}

/-- The executable total denotation of the checked file. -/
def CheckedFile.denote (c : CheckedFile text macros) :
    Env c.program.bindings × c.program.shape.Meaning :=
  c.program.code.denote ((), ())

/-- The original file terminates silently with the denoted result. Every
smaller or larger budget either yields that store or can resume to it. -/
def CheckedFile.Safe (c : CheckedFile text macros) : Prop :=
  ∃ out N, Silent (start c.body c.input).store.world out.world ∧
    Related c.program.bindings c.program.shape c.denote out ∧
    ForspSyntax.runFile N text macros = .ok (.done out) ∧
    ∀ n, ForspSyntax.runFile n text macros = .ok (.done out) ∨
      ∃ cfg, ForspSyntax.runFile n text macros = .ok (.more cfg) ∧
        Forsp.run rules handler N cfg = .done out

end Silmaril.Calculi.ForspCheck
