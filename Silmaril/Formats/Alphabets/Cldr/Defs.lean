module

public import Silmaril.Formats.Alphabets.Core.Defs

/-!
# CLDR exemplar sets

An exemplar set of the Unicode Common Locale Data Repository lists the characters a
locale needs. UTS #35 (Part 2, *Character Elements*) defines three of them. This
catalog reads all three.

* `main`: the characters in common use, such as `a`–`z` and `ß` for German. These
  are the main letters, with multi-character items such as Czech `ch` or
  Hungarian `dzs` where CLDR gives them.
* `auxiliary`: characters seen in loanwords and names, such as `é` in German or
  `ç` in English. Main plus auxiliary is the extended variant of the alphabet.
* `index`: the uppercase labels of an alphabetical index, for example Czech `CH`
  and Hungarian `DZS`, or Hebrew without final forms.

The data (`Cldr.Data`) is generated from CLDR release 49 by
`scripts/alphabets/cldr.py`, which records the source commit and the SHA-256 of every
file. It covers 34 European locales across the Latin, Greek and Cyrillic scripts,
and Arabic and Hebrew for the abjad cross-checks.

**What the data does and does not say.** UTS #35 defines exemplar sets as *sets*. The
items are kept in file order, which for these locales follows the alphabet, as in
Norwegian, which puts `æ ø å` after `z`. The catalog makes no collation claim from
that order. Membership (`Graphemic.mem`) and the index labels are the source-backed
content. An item is a literal code-point sequence in NFC as CLDR writes it. Some
items (Dutch `íj́`) carry combining marks. Canonically equivalent decomposed text is
not normalized by this catalog.

**Ambiguity by language.** The same text can belong to several languages, and the
same letter can be spelled in several ways. The `Thms` module proves examples. Romanian
comma-below `ș ț` are main letters while cedilla `ş ţ` are auxiliary. Turkish
distinguishes dotless `ı` from `i`. Hungarian `dzs` is one index letter, made of
items that are also letters.
-/

@[expose] public section

namespace Silmaril.Formats.Alphabets.Cldr

/-- A coarse geographic grouping, for coverage reporting only. -/
inductive Group where
  | west | south | north | central | east | other
  deriving DecidableEq, Repr

/-- The three exemplar sets of a locale. -/
structure Exemplars where
  /-- The CLDR locale identifier, for example `"fr"`. -/
  locale : String
  /-- The English name of the language. -/
  name : String
  /-- The ISO 15924 script code. -/
  script : String
  /-- The grouping used in the documentation. -/
  group : Group
  /-- The main (standard) set. -/
  main : Graphemic
  /-- The auxiliary set. -/
  auxiliary : Graphemic
  /-- The index labels. -/
  index : Graphemic

namespace Exemplars

variable (E : Exemplars)

/-- Main and auxiliary items together: the extended alphabet. -/
def extended : List String := E.main.items ++ E.auxiliary.items

/-- An item of the main or auxiliary set. -/
def memExtended (s : String) : Bool := E.main.mem s || E.auxiliary.mem s

/-- The main items of two or more scalar values (digraphs, trigraphs, marked letters). -/
def digraphs : List String := E.main.sequences

/-- Every character of the text is a main exemplar character, case-folded to lowercase.
This simple check reads one scalar value at a time. Use `E.main.segment?` to read
digraphs. -/
def coversLower (s : String) : Bool :=
  s.toList.all fun c => E.main.mem c.toLower.toString

end Exemplars

end Silmaril.Formats.Alphabets.Cldr
