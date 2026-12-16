module

public import Silmaril.Prelude.CEnum.Defs

/-! # Finite constructor order independent of C discriminant codes -/

@[expose] public section
namespace Silmaril.CEnum

universe u
variable {T : Type u} [CEnum T]

/-- Source values of a specific constructor. An arm can be empty or carry
arbitrary data, even when the stored discriminant has no fields. -/
abbrev Arm (T : Type u) [CEnum T] (t : Tag T) := {x : T // project x = t}

/-- A typed view that retains the entire source value. -/
def split (x : T) : Σ t : Tag T, Arm T t := ⟨project x, x, rfl⟩

/-- Reconstruct a value using the inverse supplied by its storage certificate. -/
def valueAt (S : Type) [CEnum S] [Ordinal S] [CLayout.HasType S]
    [CLayout.HasType (Code S)] [Stored S] (i : Fin (Ordinal.count S)) : S :=
  Stored.restore (Ordinal.tagAt i)

end Silmaril.CEnum
