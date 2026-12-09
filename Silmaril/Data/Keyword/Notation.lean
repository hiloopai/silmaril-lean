module

public import Silmaril.Data.Keyword.Defs
public meta import Silmaril.Data.Keyword.Defs
public import Lean

/-!
# Keyword declaration notation

`keywordSetAsciiFold![...]` and `keywordSetExact![...]` build a
`KeywordSet` from one spelling list.  The macro validates duplicates (after
normalization for ASCII-folded sets), sorts the canonical support, and derives
its byte-trie backend from that support.
-/

@[expose] public section

namespace Silmaril.Data.Keyword

open Lean Macro

private meta def macroBytes (s : String) : Bytes :=
  stringBytes s

private meta def macroNormalizeAsciiFold? (s : String) : Option String := do
  let bs ← normalizeBytes? .insensitive (macroBytes s)
  String.fromUTF8? ⟨bs.toArray⟩

private meta def macroCanonical (items : Array String) : List String :=
  let pairs := items.toList.map fun s => (macroBytes s, s)
  let sorted := pairs.foldr (fun p acc =>
    let rec go : List (Bytes × String) → List (Bytes × String)
      | [] => [p]
      | q :: qs =>
        match compareBytes p.1 q.1 with
        | .lt => p :: q :: qs
        | .eq => q :: qs
        | .gt => q :: go qs
    go acc) []
  sorted.map Prod.snd

private meta def findDuplicateBytes? (items : List String) : Option String :=
  let rec go (seen : List Bytes) : List String → Option String
    | [] => none
    | s :: rest =>
      let bs := macroBytes s
      if bs ∈ seen then some s else go (bs :: seen) rest
  go [] items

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
  let canonical := macroCanonical normalized
  let terms ← canonical.toArray.mapM fun s => do
    let lit : TSyntax `str := ⟨Syntax.mkStrLit s⟩
    `(term| Silmaril.Data.Keyword.stringBytes $lit)
  `(term| ({ policy := Silmaril.Data.Keyword.AsciiCase.insensitive, support :=
    Silmaril.Data.Keyword.Support.ofKeys [$terms,*] (by decide +kernel) (by decide +kernel) } :
    Silmaril.Data.Keyword.KeywordSet))

/-- Declare an exact, case-sensitive keyword set from string literals.
The macro rejects duplicate UTF-8 byte spellings. -/
macro "keywordSetExact!" "[" xs:str,* "]" : term => do
  let raw := xs.getElems
  let items ← raw.mapM fun x => do
    let some s := x.raw.isStrLit? | Macro.throwErrorAt x "expected string literal"
    pure s
  if let some dup := findDuplicateBytes? items.toList then
    Macro.throwError s!"keywordSetExact!: duplicate keyword spelling {repr dup}"
  let canonical := macroCanonical items
  let terms ← canonical.toArray.mapM fun s => do
    let lit : TSyntax `str := ⟨Syntax.mkStrLit s⟩
    `(term| Silmaril.Data.Keyword.stringBytes $lit)
  `(term| ({ policy := Silmaril.Data.Keyword.AsciiCase.sensitive, support :=
    Silmaril.Data.Keyword.Support.ofKeys [$terms,*] (by decide +kernel) (by decide +kernel) } :
    Silmaril.Data.Keyword.KeywordSet))

end Silmaril.Data.Keyword
