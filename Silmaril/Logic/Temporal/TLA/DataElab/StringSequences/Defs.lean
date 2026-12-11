module

public import Silmaril.Logic.Temporal.TLA.DataElab.Strings.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs

/-! # `STRING` with the pinned `Len`, `\o` and `SubSeq`

This opt-in profile composes the two checked lowerings that already exist:

* the slices profile of `Sequences.Slices`: the pinned Sequences `Len`, `\o`
  and `SubSeq` expand from their own parsed bodies, and only the pinned
  Naturals stubs are primitives, at their parsed declaration IDs;
* the strings profile of `Strings`: the builtin `STRING` lowers to the nullary
  primitive at `Strings.stringId`, interpreted as `Seq(Char)` over a
  caller-chosen repertoire.

Both are fields of the same lowering configuration, so no source text is
rewritten and no operator is stubbed: a string literal is the decoded
`Value.string`, and `"ab" \o "c"` is the pinned `\o` body applied to two
such tuples. The withheld Sequences declarations (`Seq`, `Append`, `Head`,
`Tail`, `SelectSeq`) and the unadmitted Naturals stubs fail at their pinned
IDs, as in the slices profile. Every other profile is unchanged.

See `docs/projects/logic/tla-strings.md`. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.StringSequences

open Resolution Data.Tagged
open DataElab.Tagged (NumericPrimitive Policy CollectionPolicy)
open Sequences.Slices (Standards bodySite bodyBinder concatUnit subSeqUnit)

universe u

@[expose] public section

/-- The pinned Naturals stubs of the slices profile, and the nullary `STRING`. -/
def signature : ExternalSignature := fun id =>
  if id = Strings.stringId then some 0 else Sequences.Slices.signature id

theorem stringId_admitted : signature Strings.stringId = some 0 := by simp [signature]

local macro "resolve_numeric" : tactic => `(tactic|
  simp [signature, Strings.stringId, Sequences.Slices.signature, Sequences.parsedNumericAt,
    Sequences.naturalsId, Sequences.revision, List.lookup])

/-- A registry resolved with the two pinned standards under their reserved IDs. -/
structure Checked where
  private mk ::
  registry : CheckedRegistry

abbrev Expr := Term signature .collections

/-- The lowered `STRING`. -/
def stringSet : Expr := .external Strings.stringId 0 stringId_admitted []

/-! ### Expanded body shapes

The same pinned bodies as `Sequences.Slices`, over this profile's signature. -/

/-- A call of a pinned Naturals stub at its parsed unit. -/
def numeric (unit : Nat) (op : NumericPrimitive)
    (found : Sequences.parsedNumericAt
      (.declared ⟨Sequences.naturalsId, [.unit unit]⟩) = some op)
    (args : List Expr) : Expr :=
  .external (.declared ⟨Sequences.naturalsId, [.unit unit]⟩) op.arity
    (by simp [signature, Strings.stringId, Sequences.Slices.signature, found]) args

def natTerm : Expr := numeric 0 .naturals (by resolve_numeric) []
def plusTerm (a b : Expr) : Expr := numeric 1 .add (by resolve_numeric) [a, b]
def minusTerm (a b : Expr) : Expr := numeric 2 .sub (by resolve_numeric) [a, b]
def leqTerm (a b : Expr) : Expr := numeric 7 .le (by resolve_numeric) [a, b]
def intervalTerm (a b : Expr) : Expr := numeric 11 .interval (by resolve_numeric) [a, b]

/-- `Len(s) == CHOOSE n \in Nat : DOMAIN s = 1..n` with its choice slot. -/
def lenTerm (slot : Nat) (s : Expr) : Expr :=
  .choose slot (some natTerm) (.eq false (.graphDomain rfl s) (intervalTerm (.numeral 1) (.witness slot)))

/-- The pinned `s \o t` body, with operand copies as in `Slices.concatTerm`. -/
def concatTerm (key a b c d : Nat) (s₁ t₁ s₂ s₃ t₂ s₄ : Expr) : Expr :=
  .function rfl (bodySite concatUnit) (bodyBinder concatUnit) key
    (intervalTerm (.numeral 1) (plusTerm (lenTerm a s₁) (lenTerm b t₁)))
    (.ite (leqTerm (.witness key) (lenTerm c s₂)) (.index rfl s₃ (.witness key))
      (.index rfl t₂ (minusTerm (.witness key) (lenTerm d s₄))))

/-- The pinned `SubSeq(s, m, n)` body, with operand copies as in `Slices.subSeqTerm`. -/
def subSeqTerm (key : Nat) (s m₁ n m₂ : Expr) : Expr :=
  .function rfl (bodySite subSeqUnit) (bodyBinder subSeqUnit) key
    (intervalTerm (.numeral 1) (plusTerm (.numeral 1) (minusTerm n m₁)))
    (.index rfl s (plusTerm (.witness key) (minusTerm m₂ (.numeral 1))))

end

public def resolve (standards : Standards) (inputs : Registry) (root : ModuleId) :
    Except Resolution.Diagnostic Checked := do
  return ⟨(← Sequences.Slices.resolve standards inputs root).registry⟩

/-- Select a closed constant- or state-level definition with the ordinary
collection lowering. The slices profile's admitted Sequences declarations
expand from their pinned bodies, its withheld declarations and unadmitted
Naturals stubs fail at their pinned IDs, and `STRING` lowers to `stringSet`.
Qualified calls go through the checked INSTANCE replay, as in the slices
profile. -/
public def Checked.lowerState (checked : Checked) (maxDepth : Nat) (id : BindingId) :
    Except Endpoints.Diagnostic (CheckedExpr signature .collections) :=
  Endpoints.lowerStateIn checked.registry [] signature .collections maxDepth id
    { parsedPrimitive := Sequences.Slices.Profile.slices.keepsPrimitive
      primitiveBuiltin := (· == Strings.stringName) } (allowInstances := true)

/-- `STRING` is `Seq(Char)` over the repertoire, and the pinned Naturals stubs
are the tagged numeric primitives. -/
@[expose] public noncomputable def external (policy : Policy.{u}) (repertoire : Repertoire) :
    ExternalInterpretation Value.{u} signature :=
  fun id arity admitted =>
    if h : id = Strings.stringId then Strings.strings repertoire arity
    else Sequences.Slices.external policy id arity (by simpa [signature, h] using admitted)

/-- Evaluate a lowered term with the tagged collection and Boolean adapters. -/
@[expose] public noncomputable def eval (policy : Policy.{u}) (collection : CollectionPolicy.{u})
    (repertoire : Repertoire) (valuation : Valuation Value.{u}) (term : Expr)
    (w : Nat → Value.{u}) : Value.{u} :=
  term.eval (policy.collectionOperations collection) policy.booleans (external policy repertoire)
    valuation w

/-- The term has the value under every witness assignment. -/
@[expose] public def Denotes (policy : Policy.{u}) (collection : CollectionPolicy.{u})
    (repertoire : Repertoire) (valuation : Valuation Value.{u}) (term : Expr) (value : Value.{u}) :
    Prop :=
  ∀ w, eval policy collection repertoire valuation term w = value

end Silmaril.Logic.Temporal.TLA.DataElab.StringSequences
