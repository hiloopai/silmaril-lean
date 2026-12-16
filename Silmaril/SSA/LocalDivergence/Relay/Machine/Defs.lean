module

public import Silmaril.SSA.LocalDivergence.Relay.Nominal.Defs

/-!
# Relay instructions in Neel Krishnaswami's pool calculus

See NOTICES/KrishnaswamiSSA for the source revision and attribution.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay
open Nom

/-- Choose a private name fresh for the register and an arbitrary capacity together. -/
def pickChoices (w : World) : Set (Res ℤ ((ℤ × ℕ) × World)) :=
  {o | ∃ (x : ℤ) (k : ℕ), x ∉ supp w ∧ o = Res.mk {x} ((x, k), w)}

/-- Reading and writing require the exclusive register. Waiting blocks unconditionally. -/
def engine : Machine ℤ sig World where
  step
    | ⟨.pick, _⟩, w => some (pickChoices w)
    | ⟨.read, _⟩, none => none
    | ⟨.read, _⟩, some m => some {Res.mk ∅ (m.val, some m)}
    | ⟨.write, _⟩, none => none
    | ⟨.write, m⟩, some _ => some {Res.mk ∅ ((), some (Excl.mk m))}
    | ⟨.wait, _⟩, _ => some ∅

end SSA.LocalDivergence.Relay
