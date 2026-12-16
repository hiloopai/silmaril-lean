module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.Obs.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/ThreadParts.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type} [NomSepAlg 𝔸 W] {Fml : Type}
  [Nominal 𝔸 Fml]

/-- A part with no state, no token and the obligation token `o`, beside a part with no obligation
token. -/
theorem join_obs (p : Part 𝔸 W Fml) (o : Obs) :
    Join ((emp, o) : LPart 𝔸 W Fml) (p, Obs.none) (p, o) :=
  ⟨join_comm (join_emp p), Obs.join_none_right o⟩

/-- Two parts with no obligation token, beside each other. -/
theorem join_none {p p' pp : Part 𝔸 W Fml} (h : Join p p' pp) (o : Obs) :
    Join ((p, Obs.none) : LPart 𝔸 W Fml) (p', o) (pp, o) :=
  ⟨h, Obs.join_none_left o⟩

/-- (W1) for parts: the names of a join. -/
theorem psupp (hW1 : NomSepAlg.W1 𝔸 W) {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) c = supp a ∪ supp b :=
  part_W1 hW1 _ _ _ h

/-- A cell has the same names held or not. -/
theorem supp_cell_setHeld (ℓ : 𝔸) (cl : LCell Fml) (b : Bool) :
    supp (𝔸 := 𝔸) (cell W ℓ (cl.setHeld b)) = supp (cell W ℓ cl) := by
  rw [supp_cell, supp_cell]
  rfl

end Ref

end SSA.Specified
