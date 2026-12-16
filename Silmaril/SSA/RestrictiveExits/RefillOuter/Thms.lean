module

public import Silmaril.SSA.RestrictiveExits.RefillOuter.Defs
import Silmaril.Proofs.SSA.RestrictiveExits.RefillOuter.Separate

/-!
# Necessary outer laws for the standard havoc equations

Neel Krishnaswami's *ssa-v2*, concurrent equations §4.8.
See [the guide](../../../../docs/projects/compilers/ssa-havoc-outer.md).
-/

public section
namespace SSA.HavocIndependence

open Ref SSA.Std HavocDerivations Silmaril.SSA.RestrictiveExits.Outer
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {A : Law → Prop}
local notation "S" => Der (specs 𝔸) (eff 𝔸) (ax 𝔸)

/-- All eleven exchanges and whole-lock cancellation are insufficient. -/
theorem outer_no_exchange (n : Size) (a : Instruction)
    (L : LTyR (thr 𝔸).parts Γ (.arr (sig.etrg a.code))) :
    ¬ S withoutCreation (.eqReg true L (program n a .before) (program n a .after) (entry n a)) :=
  Arguments.separate (.inl rfl)

theorem outer_no_past (a : Instruction) (L : LTyR (thr 𝔸).parts Γ (.arr (sig.etrg a.code))) :
    ¬ S withoutCreation (.eqReg true L (program .two a .both) (program .two a .after) (entry .two a)) :=
  Arguments.separate (.inr ⟨rfl, rfl⟩)

/-- Every sufficient selection admits at least one of three cancellations.
This necessary condition does not assert that any of them suffice. -/
theorem needs_creation {n : Size} {a : Instruction} {p : Placement}
    {L : LTyR (thr 𝔸).parts Γ (.arr (sig.etrg a.code))}
    (h : p = .before ∨ (p = .both ∧ n = .two))
    (d : S A (.eqReg true L (program n a p) (program n a .after) (entry n a))) :
    A .forkJoin ∨ A .forkFirst ∨ A .newlockDestroy :=
  Arguments.needs h d

/-- Exact classification of the two absorption tests for every selection
contained in the twelve laws. -/
theorem outer_past_iff (sub : ∀ c, A c → withoutCreation c) (n : Size) (a : Instruction) :
    S A (.eqReg true (exit n a) (program n a .both) (program n a .after) (entry n a)) ↔ n = .one := by
  cases n
  · exact ⟨fun _ => rfl, fun _ => .base ((past_iff .one a).mpr rfl)⟩
  · exact ⟨fun d => (outer_no_past a _ (d.mono sub)).elim, fun h => by cases h⟩

end SSA.HavocIndependence
