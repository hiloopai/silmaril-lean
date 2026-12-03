module

public import Silmaril.Prelude.PossibleString.Footprint.Interval.Defs
import Silmaril.Prelude.PossibleString.Footprint.Thms
import Silmaril.Prelude.PossibleString.Interval.Thms

/-! Proofs for `Silmaril.Prelude.PossibleString.Footprint.Interval.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.PossibleString.FootprintInterval

open Silmaril.PossibleString Silmaril.PossibleString.Footprint

theorem tiles_splitAt' (i : Interval) (cut : Nat) (h : i.lo ≤ cut ∧ cut ≤ i.hi) :
    Tiles (fun b : Bool => bif b then ofInterval (i.splitAt cut).1
      else ofInterval (i.splitAt cut).2) (ofInterval i) := by
  have hd : Disjoint (ofInterval (i.splitAt cut).1) (ofInterval (i.splitAt cut).2) := by
    rw [disjoint_iff_forall_mem]
    intro x hx hy
    simp only [Interval.splitAt, ofInterval, mem_mk, Interval.mem_toSet, Interval.mem_mk] at hx hy
    omega
  have hu : ofInterval (i.splitAt cut).1 ⊔ ofInterval (i.splitAt cut).2 = ofInterval i := by
    ext x
    simp only [Interval.splitAt, ofInterval, mem_sup, mem_mk, Interval.mem_toSet,
      Interval.mem_iff]
    omega
  exact hu ▸ tiles_cond_iff.2 hd

end Silmaril.Proofs.Prelude.PossibleString.FootprintInterval
