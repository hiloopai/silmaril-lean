module

/-! Relations over a fixed index and fixed body families. Composition keeps the
same typed middle family; every operation carries its own semantic bound. -/

@[expose] public section

namespace Silmaril.Formats.Dasl.TranslationRecord

universe u v w x

abbrev Relation {Index : Type u} (Source : Index → Type v) (Target : Index → Type w) :=
  (i : Index) → Source i → Target i → Prop

namespace Relation

variable {Index : Type u} {Source : Index → Type v} {Middle : Index → Type w} {Target : Index → Type x}

def Included (left right : Relation Source Target) : Prop :=
  ∀ ⦃i a b⦄, left i a b → right i a b

def union (left right : Relation Source Target) : Relation Source Target :=
  fun i a b => left i a b ∨ right i a b

def compose (first : Relation Source Middle) (second : Relation Middle Target) : Relation Source Target :=
  fun i a b => ∃ mid, first i a mid ∧ second i mid b

/-- Both alternatives must fit the same semantic ceiling. -/
theorem union_within {left right ceiling : Relation Source Target}
    (hl : Included left ceiling) (hr : Included right ceiling) :
    Included (union left right) ceiling := by
  intro _ _ _ h
  exact h.elim (fun left => hl left) (fun right => hr right)

/-- A composition needs a soundness law from the two input ceilings to
the chosen output ceiling. The existential uses one and the same middle body. -/
theorem compose_within {first firstCeiling : Relation Source Middle}
    {second secondCeiling : Relation Middle Target} {ceiling : Relation Source Target}
    (hf : Included first firstCeiling) (hs : Included second secondCeiling)
    (law : Included (compose firstCeiling secondCeiling) ceiling) :
    Included (compose first second) ceiling := by
  intro _ _ _ ⟨mid, f, s⟩
  exact law ⟨mid, hf f, hs s⟩

end Relation
end Silmaril.Formats.Dasl.TranslationRecord
