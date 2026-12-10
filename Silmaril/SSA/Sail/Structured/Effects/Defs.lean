module

public import Init.Data.List

/-!
# Closed effects in the March 2017 Sail guide

Gray et al., §4.5 (pp. 18–19), requires an explicit function declaration to
match the set of possible body effects exactly. Both sets are inputs here.
See [the profile](../../../../../docs/projects/systems/sail/sail-2017-effects.md).
-/

@[expose] public section

namespace Silmaril.Sail.Structured.Effects2017

/-- The §4.5 alphabet. The guide's examples spell `wmea` as `eamem`. -/
inductive BaseEffect where
  | rreg | wreg | rmem | wmem | wmea | wmv | barr | depend
  | undef | unspec | nondet | escape | lset | lret
  deriving DecidableEq, Repr

/-- Supported in explicit source declarations. Section 4.5 describes
`unspec` as unsupported and `lset` and `lret` as internal. -/
def BaseEffect.Declarable (e : BaseEffect) : Prop :=
  e ≠ .unspec ∧ e ≠ .lset ∧ e ≠ .lret

instance (e : BaseEffect) : Decidable e.Declarable :=
  inferInstanceAs (Decidable (e ≠ .unspec ∧ e ≠ .lset ∧ e ≠ .lret))

/-- Closed effect expressions. A list presents a finite set, with order
and repetition immaterial to its meaning. -/
inductive Closed where
  | pure
  | set (effects : List BaseEffect)
  | union (left right : Closed)
  deriving Repr

/-- Set membership by the meaning of each expression form. -/
def Closed.Has : Closed → BaseEffect → Prop
  | .pure, _ => False
  | .set es, e => e ∈ es
  | .union l r, e => l.Has e ∨ r.Has e

/-- Absence of any possible effect, as required for a top-level let (§6.4). -/
def Closed.Pure (es : Closed) : Prop := ∀ e, ¬es.Has e

/-- Exact compatibility, independently of source admissibility. -/
def Compatible (declared possible : Closed) : Prop :=
  ∀ e, declared.Has e ↔ possible.Has e

/-- Profile for explicit declarations with a supplied possible-effect set. -/
def DeclarationOK (declared possible : Closed) : Prop :=
  (∀ e, declared.Has e → e.Declarable) ∧ Compatible declared possible

/-- Enumerate occurrences. No deduplication is required for membership tests. -/
def Closed.toList : Closed → List BaseEffect
  | .pure => []
  | .set es => es
  | .union l r => l.toList ++ r.toList

def Closed.isPure (es : Closed) : Bool := es.toList.isEmpty

/-- Two finite inclusions detect both omitted and surplus effects. -/
def checkCompatible (declared possible : Closed) : Bool :=
  let d := declared.toList
  let p := possible.toList
  decide (p ⊆ d ∧ d ⊆ p)

def checkDeclaration (declared possible : Closed) : Bool :=
  declared.toList.all (fun e => decide e.Declarable) && checkCompatible declared possible

end Silmaril.Sail.Structured.Effects2017
