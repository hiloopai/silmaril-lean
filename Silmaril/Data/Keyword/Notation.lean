module

public import Silmaril.Data.Keyword.Defs
public meta import Silmaril.Data.Keyword.Defs
public import Lean

/-!
# Keyword declaration notation

`keywordSetAsciiFold![...]` and `keywordSetExact![...]` build a
`KeywordSet` from one spelling list.  `keywordMapAsciiFold! (α := T) [...]` and
`keywordMapExact! (α := T) [...]` build a `KeywordMap T` from keyed payload
terms.  The macros validate duplicate keys (after normalization for
ASCII-folded declarations), sort the canonical support, and derive indexed
tries from that support.
-/

@[expose] public section

namespace Silmaril.Data.Keyword

open Lean Macro

private meta def macroBytes (s : String) : Bytes :=
  stringBytes s

private meta def macroNormalizeAsciiFold? (s : String) : Option String := do
  let bs ← normalizeBytes? .insensitive (macroBytes s)
  String.fromUTF8? ⟨bs.toArray⟩

private meta def insertCanonical {α : Type} (keyOf : α → String) (item : α) : List α → List α
  | [] => [item]
  | x :: xs =>
    match compareBytes (macroBytes (keyOf item)) (macroBytes (keyOf x)) with
    | .lt => item :: x :: xs
    | .eq => x :: xs
    | .gt => x :: insertCanonical keyOf item xs

private meta def macroCanonical (items : Array String) : List String :=
  items.toList.foldr (insertCanonical id) []

private meta def macroCanonicalByKey {α : Type} (keyOf : α → String) (items : Array α) : List α :=
  items.toList.foldr (insertCanonical keyOf) []

private meta def findDuplicateBytes? (items : List String) : Option String :=
  let rec go (seen : List Bytes) : List String → Option String
    | [] => none
    | s :: rest =>
      let bs := macroBytes s
      if bs ∈ seen then some s else go (bs :: seen) rest
  go [] items

private meta def keyTerms (items : List String) : MacroM (Array (TSyntax `term)) :=
  items.toArray.mapM fun s => do
    let lit : TSyntax `str := ⟨Syntax.mkStrLit s⟩
    `(term| Silmaril.Data.Keyword.stringBytes $lit)

private meta def supportTerm (policy : TSyntax `term) (keys : List String) : MacroM (TSyntax `term) := do
  let terms ← keyTerms keys
  `(term| ({ policy := $policy, support :=
    Silmaril.Data.Keyword.Support.ofKeys [$terms,*] (by decide +kernel) (by decide +kernel) } :
    Silmaril.Data.Keyword.KeywordSet))

/-- Declare an ASCII-case-insensitive keyword set from string literals.
The macro rejects non-ASCII spellings and duplicates after ASCII folding. -/
macro "keywordSetAsciiFold!" "[" xs:str,* "]" : term => do
  let raw := xs.getElems
  let normalized ← raw.mapM fun x => do
    let some s := x.raw.isStrLit? | Macro.throwErrorAt x "expected string literal"
    match macroNormalizeAsciiFold? s with
    | some folded => pure folded
    | none => Macro.throwErrorAt x "keywordSetAsciiFold!: keyword is not ASCII; ASCII-insensitive sets fold only A-Z and reject non-ASCII bytes"
  if let some dup := findDuplicateBytes? normalized.toList then
    Macro.throwError s!"keywordSetAsciiFold!: duplicate normalized keyword {repr dup}"
  supportTerm (← `(term| Silmaril.Data.Keyword.AsciiCase.insensitive)) (macroCanonical normalized)

/-- Declare an exact, case-sensitive keyword set from string literals.
The macro rejects duplicate UTF-8 byte spellings. -/
macro "keywordSetExact!" "[" xs:str,* "]" : term => do
  let raw := xs.getElems
  let items ← raw.mapM fun x => do
    let some s := x.raw.isStrLit? | Macro.throwErrorAt x "expected string literal"
    pure s
  if let some dup := findDuplicateBytes? items.toList then
    Macro.throwError s!"keywordSetExact!: duplicate keyword spelling {repr dup}"
  supportTerm (← `(term| Silmaril.Data.Keyword.AsciiCase.sensitive)) (macroCanonical items)

declare_syntax_cat keywordMapEntry
syntax (name := keywordMapEntry) "(" str "," term ")" : keywordMapEntry

private meta def normalizedAsciiEntries (raw : Array (String × TSyntax `term)) : MacroM (Array (String × TSyntax `term)) :=
  raw.mapM fun (s, v) => do
    match macroNormalizeAsciiFold? s with
    | some folded => pure (folded, v)
    | none => Macro.throwError s!"keywordMapAsciiFold!: keyword {repr s} is not ASCII; ASCII-insensitive maps fold only A-Z and reject non-ASCII bytes"

private meta def parseMapEntries (entries : Array (TSyntax `keywordMapEntry)) :
    MacroM (Array (String × TSyntax `term)) :=
  entries.mapM fun entry => do
    match entry with
    | `(keywordMapEntry| ($k:str, $v:term)) =>
      let some s := k.raw.isStrLit? | Macro.throwErrorAt k "expected string literal"
      pure (s, v)
    | _ => Macro.throwErrorAt entry "expected (\"keyword\", payload)"

private meta def keywordMapTerm (ty : TSyntax `term) (policy : TSyntax `term)
    (items : Array (String × TSyntax `term)) : MacroM (TSyntax `term) := do
  if let some dup := findDuplicateBytes? (items.toList.map Prod.fst) then
    Macro.throwError s!"keyword map: duplicate normalized keyword {repr dup}"
  let canonical := macroCanonicalByKey Prod.fst items
  let keys := canonical.map Prod.fst
  let keyTerms ← keyTerms keys
  let values := canonical.map Prod.snd |>.toArray
  `(term| (⟨({ policy := $policy, support :=
      Silmaril.Data.Keyword.Support.ofKeys [$keyTerms,*] (by decide +kernel) (by decide +kernel) } :
      Silmaril.Data.Keyword.KeywordSet),
    (#[$values,*] : Array $ty), by decide +kernel⟩ :
    Silmaril.Data.Keyword.KeywordMap $ty))

/-- Declare an ASCII-insensitive keyword map.  Entries are `(spelling, payload)`;
keys are normalized and sorted, while payload terms elaborate with type `α`. -/
macro "keywordMapAsciiFold!" "(" "α" ":=" ty:term ")" "[" entries:keywordMapEntry,* "]" : term => do
  let parsed ← parseMapEntries entries.getElems
  let normalized ← normalizedAsciiEntries parsed
  keywordMapTerm ty (← `(term| Silmaril.Data.Keyword.AsciiCase.insensitive)) normalized

/-- Declare an exact, case-sensitive keyword map.  Entries are `(spelling,
payload)`; duplicate key bytes are rejected but duplicate payload values are
allowed. -/
macro "keywordMapExact!" "(" "α" ":=" ty:term ")" "[" entries:keywordMapEntry,* "]" : term => do
  let parsed ← parseMapEntries entries.getElems
  keywordMapTerm ty (← `(term| Silmaril.Data.Keyword.AsciiCase.sensitive)) parsed

end Silmaril.Data.Keyword
