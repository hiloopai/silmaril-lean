module

public import Silmaril.SSA.MixedDerivations.Current.Defs
import Silmaril.Proofs.SSA.MixedDerivations.Current

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] {V U : RA.View 𝔸}
  {a b z : Atomic.CMem 𝔸 F}

/-- Overlapping shares agree on the first timestamp. -/
theorem seen_join {a b z : Cells 𝔸 F} (h : Join a b z) :
    Seen V z ↔ Seen V a ∧ Seen V b :=
  Proofs.SSA.MixedDerivations.seen_join h

theorem current_join (h : Join a b z) : Current V z ↔ Current V a ∧ Current V b := by
  unfold Current
  rw [cur_join h.1, seen_join h.2]
  tauto

theorem Current.smul (h : Current V a) (π : FinPerm 𝔸) : Current (π • V) (π • a) :=
  Proofs.SSA.MixedDerivations.Current.smul h π

omit [Infinite 𝔸] [Nominal 𝔸 F] in
theorem seen_single (i : 𝔸) (c : ACell F) : Seen V (FMap.single i c) ↔ c.t0 ≤ V.ts i :=
  Proofs.SSA.MixedDerivations.seen_single i c

end Silmaril.SSA.MixedDerivations
