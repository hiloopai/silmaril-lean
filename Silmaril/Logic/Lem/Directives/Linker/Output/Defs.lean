module

public import Silmaril.Logic.Lem.Directives.Linker.Presentation
public import Silmaril.Logic.Lem.Directives.Linker.Output.Spellings

/-! # Target names and warnings for canonical Lem subjects

Names here are structured paths before backend name allocation. An ASCII
alternative suppresses infix notation. No spelling licenses a replacement.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Output
open Elaboration

abbrev History := List (Subject × Admin)

def forSubject (h : History) (sym : Subject) : List Admin :=
  h.filterMap fun (subject, op) => if subject == sym then some op else none

def read (h : History) (sym : Subject) : Presentation :=
  latest sym.kind (forSubject h sym)

def defaults (fs : List Surface.File) : History :=
  (spellings fs).map fun (k, y) => (⟨.function, k⟩, .ascii y true)

/-- Explicit settings override signature defaults. On the Lem target an
unrestricted alias still affects lookup but adds no backend setting. -/
def relevant (t : Surface.Target) : Job → Bool
  | .install _ ⟨_, .directive d⟩ _ => installs t d && match d with
    | .rename .. | .renameModule .. | .asciiRep .. | .compileMessage .. | .termination .. => true
    | _ => false
  | _ => false

/-- Jobs and explicit settings are newest first. Resolve each subject
in the scope preceding its job, independent of later aliases and opens. -/
inductive Records (t : Surface.Target) (fs : List Surface.File) : List Job → History → Prop where
  | base : (spellings fs).all (fun x => simpleAscii x.2) → Records t fs [] (defaults fs)
  | skip {j js h} : relevant t j = false → Records t fs js h → Records t fs (j :: js) h
  | directive {s l d pub sym op js h} : installs t d → Metadata s d sym op →
      (sym.kind == .mod → (read h sym).renamed = none) → Records t fs js h →
      Records t fs (.install s ⟨l, .directive d⟩ pub :: js) ((sym, op) :: h)

/-- Only the initial run of ASCII capitals changes case. -/
def lowerPrefix : List Char → List Char
  | [] => []
  | x :: xs => if 'A' ≤ x ∧ x ≤ 'Z' then x.toLower :: lowerPrefix xs else x :: xs

def moduleName (t : Surface.Target) (x : String) : String :=
  match t with
  -- Keep the single-character substitution reducible during kernel replay.
  | .hol => String.ofList ((lowerPrefix x.toList).map fun c => if c = '-' then '_' else c)
  | .coq => String.ofList (lowerPrefix x.toList)
  | _ => x

def modulePart (h : History) (t : Surface.Target) (parent : Key) (x : String) : String :=
  moduleName t ((read h ⟨.mod, parent ++ [x]⟩).renamed.getD x)

def modules (h : History) (t : Surface.Target) (parent : Key) : Key → Key
  | [] => []
  | x :: xs => modulePart h t parent x :: modules h t (parent ++ [x]) xs

/-- An unqualified theory name for same-directory source module opens.
Opaque backend imports and Isabelle session paths are separate. -/
def openName (h : History) (t : Surface.Target) (path : Key) : Option String := do
  let x ← path.getLast?
  let base := modulePart h t path.dropLast x
  return if t == .hol then base ++ "Theory" else base

structure Identifier where
  path : Key
  asciiUsed : Bool
  deriving Repr, BEq

/-- Fully qualified name for an already resolved identity. The caller
decides whether a name is needed after template expansion. -/
def identifier (h : History) (t : Surface.Target) (sym : Subject) (ascii : Bool) : Option Identifier := do
  let x ← sym.key.getLast?
  if sym.kind == .mod then return ⟨modules h t [] sym.key, false⟩
  let parent := modules h t [] sym.key.dropLast
  let settings := read h sym
  if ascii then
    if let some y := settings.ascii then return ⟨parent ++ [y], true⟩
  return ⟨parent ++ [settings.renamed.getD x], false⟩

/-- The caller supplies the canonical constants used in the selected
output modules before expansion. Duplicates produce only one warning. -/
def warnings (h : History) (used : List Key) : List (Key × String) :=
  used.eraseDups.filterMap fun k => (read h ⟨.function, k⟩).message.map (k, ·)

/-- There is a message and there is no newer message for the same key. -/
def LastMessage (h : History) (k : Key) (text : String) : Prop :=
  ∃ newer older, h = newer ++ (⟨.function, k⟩, .message text) :: older ∧
    ∀ y, (⟨.function, k⟩, .message y) ∉ newer

end Silmaril.Logic.Lem.Directives.Linker.Output
