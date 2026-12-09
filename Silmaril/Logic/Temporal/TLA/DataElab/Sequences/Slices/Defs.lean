module

public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs

/-! Source interpretation of the pinned Sequences `\o` and `SubSeq`, and,
in the mixed profile, `Append`, `Head` and `Tail`.

Every admitted operator, and the `Len` that `\o` and `Tail` call, expands
from its own parsed body in the pinned Sequences module. No Sequences
declaration has a direct interpretation: only the pinned Naturals stubs are
primitives, at their parsed declaration IDs. The other Sequences
declarations are withheld. In the slices profile, selecting `Seq`, `Append`,
`Head` or `Tail` reports a missing primitive at its pinned ID; in the mixed
profile only `Seq` does. In both, `SelectSeq`, with its operator argument,
reports an unsupported primitive signature. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices

open Resolution Data.Tagged
open DataElab.Tagged (NumericPrimitive Policy)

universe u

local macro "resolve_numeric" : tactic => `(tactic|
  simp [signature, Sequences.parsedNumericAt, Sequences.naturalsId, Sequences.revision, List.lookup])

@[expose] public section

/-- Unit indices of `Len`, `s \o t`, `Append`, `Head`, `Tail` and `SubSeq` in
the pinned Sequences module. -/
def lenUnit : Nat := 2
def concatUnit : Nat := 3
def appendUnit : Nat := 4
def headUnit : Nat := 5
def tailUnit : Nat := 6
def subSeqUnit : Nat := 7

/-- Which pinned Sequences bodies expand. `slices` admits `Len`, `\o` and
`SubSeq`; `mixed` also admits `Append`, `Head` and `Tail`. -/
inductive Profile where
  | slices
  | mixed
  deriving DecidableEq, Repr

def Profile.units : Profile → List Nat
  | .slices => [lenUnit, concatUnit, subSeqUnit]
  | .mixed => [lenUnit, concatUnit, appendUnit, headUnit, tailUnit, subSeqUnit]

/-- The pinned Sequences declarations that expand from their bodies in the profile. -/
def Profile.admits (profile : Profile) (id : BindingId) : Bool :=
  profile.units.any fun unit => id == .declared ⟨Sequences.sequencesId, [.unit unit]⟩

/-- The caller attests that both trees came from the unedited standard sources
at `Sequences.revision`. The source check script verifies the exact fixture bytes. -/
structure Standards where
  naturals : Surface.Module
  sequences : Surface.Module

/-- A registry resolved with the two standards under their reserved IDs. -/
structure Checked where
  private mk ::
  registry : CheckedRegistry

/-- Only the pinned Naturals stubs have primitive interpretations. -/
def signature : ExternalSignature := fun id =>
  (Sequences.parsedNumericAt id).map NumericPrimitive.arity

/-- The Sequences declarations that expand from their pinned bodies in the slices profile. -/
def admitted (id : BindingId) : Bool := Profile.slices.admits id

/-! ### Expanded body shapes

The lowering expands each call by substituting the actual terms into the
pinned body, so every occurrence of a formal is its own copy of the actual.
The shapes below name those copies separately. Their sites and binders are the
original body's. -/

abbrev Expr := Term signature .collections

/-- A call of a pinned Naturals stub at its parsed unit. -/
def numeric (unit : Nat) (op : NumericPrimitive)
    (found : Sequences.parsedNumericAt (.declared ⟨Sequences.naturalsId, [.unit unit]⟩) = some op)
    (args : List Expr) : Expr :=
  .external (.declared ⟨Sequences.naturalsId, [.unit unit]⟩) op.arity (by simp [signature, found]) args

def natTerm : Expr := numeric 0 .naturals (by resolve_numeric) []
def plusTerm (a b : Expr) : Expr := numeric 1 .add (by resolve_numeric) [a, b]
def minusTerm (a b : Expr) : Expr := numeric 2 .sub (by resolve_numeric) [a, b]
def leqTerm (a b : Expr) : Expr := numeric 7 .le (by resolve_numeric) [a, b]
def intervalTerm (a b : Expr) : Expr := numeric 11 .interval (by resolve_numeric) [a, b]

/-- `Len(s) == CHOOSE n \in Nat : DOMAIN s = 1..n` with its choice slot. -/
def lenTerm (slot : Nat) (s : Expr) : Expr :=
  .choose slot (some natTerm) (.eq false (.graphDomain rfl s) (intervalTerm (.numeral 1) (.witness slot)))

def bodySite (unit : Nat) : Site := ⟨Sequences.sequencesId, [.unit unit, .body]⟩

/-- The bound name `i` of the function constructor in a pinned body. -/
def bodyBinder (unit : Nat) : BindingId := .declared ((bodySite unit).child (.bound 0) |>.child (.binder 0))

/-- `s \o t == [i \in 1..(Len(s) + Len(t)) |-> IF i \leq Len(s) THEN s[i] ELSE t[i-Len(s)]]`.
The operand copies appear in source order: `s₁` and `t₁` in the bound, `s₂` in
the guard, `s₃` and `t₂` in the branches, and `s₄` in the subtraction. The
four `Len` choices and the key use the given slots. -/
def concatTerm (key a b c d : Nat) (s₁ t₁ s₂ s₃ t₂ s₄ : Expr) : Expr :=
  .function rfl (bodySite concatUnit) (bodyBinder concatUnit) key
    (intervalTerm (.numeral 1) (plusTerm (lenTerm a s₁) (lenTerm b t₁)))
    (.ite (leqTerm (.witness key) (lenTerm c s₂)) (.index rfl s₃ (.witness key))
      (.index rfl t₂ (minusTerm (.witness key) (lenTerm d s₄))))

/-- `SubSeq(s, m, n) == [i \in 1..(1+n-m) |-> s[i+m-1]]`, parsed as
`1 + (n - m)` and `i + (m - 1)`. `m₁` is the bound's copy of `m` and `m₂` the index's. -/
def subSeqTerm (key : Nat) (s m₁ n m₂ : Expr) : Expr :=
  .function rfl (bodySite subSeqUnit) (bodyBinder subSeqUnit) key
    (intervalTerm (.numeral 1) (plusTerm (.numeral 1) (minusTerm n m₁)))
    (.index rfl s (plusTerm (.witness key) (minusTerm m₂ (.numeral 1))))

/-- `Append(s, e) == s \o <<e>>`: the pinned `\o` body with `t₁ = <<e₁>>` and
`t₂ = <<e₂>>`. Its constructor keeps the `\o` site and binder. -/
def appendTerm (key a b c d : Nat) (s₁ e₁ s₂ s₃ e₂ s₄ : Expr) : Expr :=
  concatTerm key a b c d s₁ (.tuple rfl [e₁]) s₂ s₃ (.tuple rfl [e₂]) s₄

/-- `Head(s) == s[1]`. -/
def headTerm (s : Expr) : Expr := .index rfl s (.numeral 1)

/-- The site of the function constructor in the single arm of the pinned `Tail` body. -/
def tailArmSite : Site := (bodySite tailUnit).child (.arm 0) |>.child (.operand 1)

/-- The arm `[i \in 1..(Len(s)-1) |-> s[i+1]]` of the pinned `Tail` body.
`s₂` is the copy of `s` under `Len` and `s₃` the indexed one. -/
def tailArmTerm (key slot : Nat) (s₂ s₃ : Expr) : Expr :=
  .function rfl tailArmSite (.declared (tailArmSite.child (.bound 0) |>.child (.binder 0))) key
    (intervalTerm (.numeral 1) (minusTerm (lenTerm slot s₂) (.numeral 1)))
    (.index rfl s₃ (plusTerm (.witness key) (.numeral 1)))

/-- `Tail(s) == CASE s # << >> -> [i \in 1..(Len(s)-1) |-> s[i+1]]`, with no
OTHER. `s₁` is the guard's copy of `s`. -/
def tailTerm (key slot : Nat) (s₁ s₂ s₃ : Expr) : Expr :=
  .cases [(.eq true s₁ (.tuple rfl []), tailArmTerm key slot s₂ s₃)] none

end

public def resolve (standards : Standards) (inputs : Registry) (root : ModuleId) :
    Except Resolution.Diagnostic Checked := do
  let registry ← resolveWith .namedFunctionInstanceSyntax
    ((Sequences.naturalsId, .parsed standards.naturals []) ::
      (Sequences.sequencesId, .parsed standards.sequences [("Naturals", Sequences.naturalsId)]) ::
      inputs) root
  return ⟨registry⟩

/-- A declaration of the module at the reserved Naturals ID. The resolver
rejects a caller module under that ID, so this test is by binding identity:
a caller's own `>` or a decoy module named `Naturals` is not a stub. Parsed
Naturals bodies are tool stubs such as `a > b == a = b`, and no lowering may
expand them as definitions. -/
public def naturalsStub (id : BindingId) : Bool :=
  if let .declared site := id then site.moduleId == Sequences.naturalsId else false

private def bindPrimitive (profile : Profile) (id : BindingId) : Bool :=
  if let .declared site := id then
    -- Parsed Naturals bodies are tool stubs, and the unadmitted Sequences
    -- declarations are outside the profile. Neither expands.
    naturalsStub id ||
      (site.moduleId == Sequences.sequencesId && !profile.admits id)
  else false

/-- The lowering's primitive test in the profile: the parsed Naturals stubs and
the profile's withheld Sequences declarations stay primitive applications, so
they lower against `signature` or fail at their pinned IDs. Admitted
Sequences declarations and caller operators expand from their bodies. -/
public def Profile.keepsPrimitive (profile : Profile) (id : BindingId) : Bool :=
  bindPrimitive profile id

/-- Select a closed state expression with the ordinary collection lowering.
The profile's admitted Sequences declarations expand from their pinned
bodies. The other Sequences declarations and the unadmitted Naturals stubs
fail at their pinned IDs. The default is the slices profile.

A qualified call such as `Q!SubSeq(s, m, n)` or `Q!\o(s, t)` goes through the
checked INSTANCE replay: the resolved member names its home declaration, the
instance's substitutions are prepared in the caller's frame, and the home
body expands with the same admission and primitive tests as an unqualified
call. -/
public def Checked.lowerState (checked : Checked) (maxDepth : Nat) (id : BindingId)
    (profile : Profile := .slices) :
    Except Endpoints.Diagnostic (CheckedExpr signature .collections) :=
  Endpoints.lowerStateIn checked.registry [] signature .collections maxDepth id
    { parsedPrimitive := bindPrimitive profile } (allowInstances := true)

private noncomputable def interpret (policy : Policy.{u}) (arity : Nat) :
    (op : Option NumericPrimitive) → op.map NumericPrimitive.arity = some arity →
      Primitive Value.{u} arity
  | none, admitted => by simp at admitted
  | some op, admitted => (Option.some.inj admitted) ▸ policy.primitive op

/-- The pinned Naturals stubs, interpreted by the tagged numeric primitives. -/
public noncomputable def external (policy : Policy.{u}) :
    ExternalInterpretation Value.{u} signature :=
  fun id arity => interpret policy arity (Sequences.parsedNumericAt id)

/-- Evaluate a lowered term with the tagged collection and Boolean adapters. -/
@[expose] public noncomputable def eval (policy : Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) (term : Expr) (w : Nat → Value.{u}) : Value.{u} :=
  term.eval (policy.collectionOperations collection) policy.booleans (external policy) valuation w

/-- The term has the value under every witness assignment. -/
@[expose] public def Denotes (policy : Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) (term : Expr) (value : Value.{u}) : Prop :=
  ∀ w, eval policy collection valuation term w = value

end Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices
