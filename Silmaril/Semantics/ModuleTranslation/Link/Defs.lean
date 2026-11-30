module

public import Silmaril.Semantics.Linking.Relational.Defs
public import Silmaril.Semantics.ModuleTranslation.Defs

/-! # Translation and binary linking

Each of the two input positions and the result may use a different type. The
homogeneous square takes both input translations and the result translation to
be the same relation. All inclusions retain the source input pair and the
target output.
-/

@[expose] public section

namespace Silmaril.Semantics.ModuleTranslation.Link

open Silmaril.Semantics.Linking.Relational (LinkRel)

variable {A₁ A₂ A₃ B₁ B₂ B₃ : Type*}

/-- Translate both inputs independently, in order. -/
def paired (left : SetRel A₁ B₁) (right : SetRel A₂ B₂) : SetRel (A₁ × A₂) (B₁ × B₂) :=
  {p | (p.1.1, p.2.1) ∈ left ∧ (p.1.2, p.2.2) ∈ right}

/-- Every link-then-translate outcome factors through some pair of translated
inputs and a target link. -/
def Decomposes (source : LinkRel A₁ A₂ A₃) (target : LinkRel B₁ B₂ B₃)
    (left : SetRel A₁ B₁) (right : SetRel A₂ B₂) (output : SetRel A₃ B₃) : Prop :=
  source.comp output ≤ (paired left right).comp target

/-- Every translate-then-link outcome has a source link and a translation of
its output to that particular outcome. -/
def Lifts (source : LinkRel A₁ A₂ A₃) (target : LinkRel B₁ B₂ B₃)
    (left : SetRel A₁ B₁) (right : SetRel A₂ B₂) (output : SetRel A₃ B₃) : Prop :=
  (paired left right).comp target ≤ source.comp output

/-- Given a source link and a particular translated input pair, a target link
produces an output related to that source output. -/
def Forth (source : LinkRel A₁ A₂ A₃) (target : LinkRel B₁ B₂ B₃)
    (left : SetRel A₁ B₁) (right : SetRel A₂ B₂) (output : SetRel A₃ B₃) : Prop :=
  ∀ ⦃a b x⦄, (a, x) ∈ source → (a, b) ∈ paired left right →
    ∃ y, (b, y) ∈ target ∧ (x, y) ∈ output

/-- Transport a specified source witness along specified local translations.
The returned target witness must satisfy the caller's correspondence for
resolutions, placements, or deployments. -/
def WitnessForth {WA WB : Type*}
    (source : LinkSpec WA A₁ A₂ A₃) (target : LinkSpec WB B₁ B₂ B₃)
    (left : SetRel A₁ B₁) (right : SetRel A₂ B₂) (output : SetRel A₃ B₃)
    (witnesses : SetRel WA WB) : Prop :=
  ∀ ⦃a b x w⦄, (a, x) ∈ source w → (a, b) ∈ paired left right →
    ∃ v y, (w, v) ∈ witnesses ∧ (b, y) ∈ target v ∧ (x, y) ∈ output

/-- Compare each route after closing its outcomes under the same output
equivalence. The chosen equivalence is part of the claim. -/
def AgreesUpTo (source : LinkRel A₁ A₂ A₃) (target : LinkRel B₁ B₂ B₃)
    (left : SetRel A₁ B₁) (right : SetRel A₂ B₂) (output : SetRel A₃ B₃)
    (equiv : Setoid B₃) : Prop :=
  let equivalent : SetRel B₃ B₃ := {p | equiv.r p.1 p.2}
  (source.comp output).comp equivalent = ((paired left right).comp target).comp equivalent

/-- Restrict a link by a policy on its input pair, such as footprint
disjointness or agreement on overlapping named declarations. -/
def guardInputs {X Y : Type*} (admitted : Set X) (link : SetRel X Y) : SetRel X Y :=
  {p | p.1 ∈ admitted ∧ p ∈ link}

end Silmaril.Semantics.ModuleTranslation.Link
