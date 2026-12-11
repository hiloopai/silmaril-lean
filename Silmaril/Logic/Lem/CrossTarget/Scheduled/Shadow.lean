module

public import Silmaril.Logic.Lem.Classes.Grouping.Thms
public import Silmaril.Logic.Lem.Classes.Interpretation.Defs
public import Silmaril.Logic.Lem.ToHOL.Defs

/-! # When prepending Lem factories changes an existing choice -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Scheduled
open Classes
variable {F : Core.Fragment} {n : Nat}

/-- Scan up to the first occurrence of the old supplier. Viability
uses the entire new table, even for an older candidate whose own
prerequisites were previously missing. -/
def Preempts (all : List (Entry F)) (g : Goal n) (old : Entry F) : List (Entry F) → Prop
  | [] => False
  | r :: rest => r ≠ old ∧ (Viable all g r ∨ Preempts all g old rest)

/-- Local dictionary parameters cannot be displaced by defaults.
A change of supplier below the root also changes the evidence. -/
def Shadowed (all : List (Entry F)) : {g : Goal n} → Evidence F g → Prop
  | _, .need _ => False
  | g, .use r _ _ xs => Preempts all g r all ∨ ∃ i, Shadowed all (xs i)

/-- A specialized dictionary use with a displaced supplier somewhere
in its old tree. Unrelated classes and unused instances do not count. -/
def ShadowedUse {m} {Γ : Core.Ctx n m} {τ : Core.Ty n}
    (prior final : List (Classes.Entry F)) (u : Core.Term (Classes.source F) Γ τ) : Prop :=
  ∃ v ∈ ToHOL.refs u, ∃ i, ∃ p : Evidence F ((Symbol.signature v.sym).goals v.args i),
    Selected prior p ∧ Shadowed final p

end Silmaril.Logic.Lem.CrossTarget.Scheduled
