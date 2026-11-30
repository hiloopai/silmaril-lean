module

public import Mathlib.Data.Set.Image

@[expose] public section

/-! # Sound reductions of verification problems

Each problem type supplies its own semantic success predicate, such as source
validity or backend unsatisfiability. The generated obligations are conjunctive.
-/

namespace Silmaril.Logic

universe u v w

/-- Proving every generated obligation establishes the source judgment. -/
structure SoundReduction {Source : Type u} {Backend : Type v}
    (sourceValid : Source → Prop) (backendValid : Backend → Prop) where
  obligations : Source → Set Backend
  sound (p : Source) : (∀ q ∈ obligations p, backendValid q) → sourceValid p

namespace SoundReduction

variable {Source : Type u} {Backend : Type v} {Final : Type w}
  {sourceValid : Source → Prop} {backendValid : Backend → Prop} {finalValid : Final → Prop}

/-- Use the range of a family of obligations. The index type may vary with the source. -/
def ofIndexed {Index : Source → Type w} (emit : (p : Source) → Index p → Backend)
    (sound : ∀ p, (∀ i, backendValid (emit p i)) → sourceValid p) :
    SoundReduction sourceValid backendValid where
  obligations p := Set.range (emit p)
  sound p h := sound p fun i => h (emit p i) ⟨i, rfl⟩

/-- Use list membership as the obligation set. The semantic contract depends
only on membership. -/
def ofList (emit : Source → List Backend)
    (sound : ∀ p, (∀ q ∈ emit p, backendValid q) → sourceValid p) :
    SoundReduction sourceValid backendValid where
  obligations p := {q | q ∈ emit p}
  sound := sound

/-- Flatten two stages, retaining the final obligations of each generated
intermediate problem. -/
def comp (first : SoundReduction sourceValid backendValid)
    (second : SoundReduction backendValid finalValid) : SoundReduction sourceValid finalValid where
  obligations p := {r | ∃ q ∈ first.obligations p, r ∈ second.obligations q}
  sound p h := first.sound p fun q hq => second.sound q fun r hr => h r ⟨q, hq, hr⟩

end SoundReduction

end Silmaril.Logic
