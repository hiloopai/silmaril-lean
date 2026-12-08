module

public import Silmaril.Formats.Parser.Category.Defs
public import Silmaril.Formats.Parser.Per.Defs
public import Silmaril.Formats.PER.Defs
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section

/-!
# Reindexing fixed-carrier formats along a carrier arrow

A *carrier arrow* from `T` to `S` is a parser `P : ParseAST T S`: it reads a
`T`-value as zero or more `S`-values.  Reading every `T`-value through `P`
turns a format over `S` into a format over `T`:

`CarrierObj.reindex P : CarrierObj S ⥤ CarrierObj T`, `X ↦ ⟨X.A, pull P X.rel⟩`,

keeping each AST map.  Two arrows are used for value carriers:

* `ofPartial d` for a decoder `d : T → Option S` (read a `T`-value as at most
  one `S`-value), for example reading a CBOR item as a DASL value;
* `coPartial e` for an encoder `e : S → Option T` (a `T`-value is read as each
  `S`-value that `e` sends to it), for example JSON as DASL: a DASL value is
  read as every JSON value whose DASL reading it is.

## In what sense this embeds

Reindexing is always faithful (an AST map is kept).  It is not full and not
injective on objects in general: it forgets parses at `S`-values that no
`T`-value reads (`Covered` fails), and it merges parses of `S`-values read
from a common `T`-value (`SharedSource`, failure of `Saturated`).  A format
`Fits P` when it is both covered and saturated.  On the full subcategory
`CarrierObj.Fitting P` of fitting formats, reindexing is fully faithful and
injective on objects (`Silmaril.Formats.Parser.Reindex.Thms`).

For `coPartial e`, `SharedSource` is the decoder PER `PER.ofDecoder e`, so a
fitting format is exactly one supported on the domain of `e` whose parses are
invariant under `e`'s normalization.  For `ofPartial d`, saturation is
automatic and a fitting format is one supported on the image of `d`.

## Relation to `Formats.Transport`

For functional arrows this coincides with the shared `Formats.Transport` API
through `CarrierObj.toEncCat`: `reindex (ofPartial d)` is `Decoder.pullFormat`
and `reindex (coPartial e)` is `pushPartialFunctor e`, with `Fits` equal to
`supportedBy` and `pushSupportedBy` (`Silmaril.Formats.Parser.Reindex.Transport.Thms`).
Use `Transport` for decoders and codecs; this module adds relational
(ambiguous) arrows, for example a carrier parser with several readings.
-/

namespace Silmaril.Formats.Parser

open CategoryTheory

universe u u' u'' v

namespace ParseAST

variable {S : Type u} {T : Type u'} {A : Type v}

/-- Converse graph of a partial encoder: `t` is read as `s` when `e s = some t`. -/
def coPartial (e : S → Option T) : ParseAST T S := fun t s => e s = some t

/-- `s` and `s'` are read from a common `T`-value. -/
def SharedSource (P : ParseAST T S) (s s' : S) : Prop := ∃ t, P t s ∧ P t s'

/-- Every parsed `S`-value is read from some `T`-value. -/
def Covered (P : ParseAST T S) (R : ParseAST S A) : Prop := ∀ ⦃s a⦄, R s a → ∃ t, P t s

/-- Parses are invariant under having a common `T`-source. -/
def Saturated (P : ParseAST T S) (R : ParseAST S A) : Prop :=
  ∀ ⦃s s' a⦄, R s a → SharedSource P s s' → R s' a

/-- The formats on which reindexing along `P` is fully faithful. -/
def Fits (P : ParseAST T S) (R : ParseAST S A) : Prop := Covered P R ∧ Saturated P R

namespace CarrierObj

/-- Reindex a fixed-carrier format along a carrier arrow, keeping AST maps. -/
def reindex (P : ParseAST T S) : CarrierObj.{u, v} S ⥤ CarrierObj.{u', v} T where
  obj X := ⟨X.A, pull P X.rel⟩
  map f := ⟨f.ast, fun _ _ ⟨s, hP, h⟩ => ⟨s, hP, f.sound h⟩⟩

/-- Fixed-carrier formats that fit a carrier arrow. -/
def fits (P : ParseAST T S) : ObjectProperty (CarrierObj.{u, v} S) := fun X => Fits P X.rel

/-- The full subcategory of formats fitting `P`. -/
abbrev Fitting (P : ParseAST T S) := (fits.{u, u', v} P).FullSubcategory

/-- Reindexing restricted to fitting formats. -/
def reindexFitting (P : ParseAST T S) : Fitting.{u, u', v} P ⥤ CarrierObj.{u', v} T :=
  (fits P).ι ⋙ reindex P

end CarrierObj

end ParseAST

end Silmaril.Formats.Parser
