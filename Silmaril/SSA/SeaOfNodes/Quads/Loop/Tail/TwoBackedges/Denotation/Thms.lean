module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.Denotation.Defs
import Silmaril.Proofs.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.Denotation.Correctness

/-! Adequacy of the partial denotation for the original five-block runner. -/

public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges

open Diamond (Model Signature ValueSort sortValue)
open Blocks (Bank)

universe u v w

variable {Data : Type u} {Op : Signature.{u, v} Data}
variable {regs : List (ValueSort Data)} {out : ValueSort Data}

/-- A value belongs to the partial denotation exactly when the native source
returns that value from the same bank with some finite block budget. -/
theorem Program.mem_denote_iff_native (p : Program Op regs out) (m : Model.{u, v, w} Op)
    (input : Bank (regs := regs) m) (value : sortValue m.value out) :
    value ∈ p.denote m input ↔ ∃ fuel, p.source.runFrom m fuel 0 input = some value :=
  DenotationProofs.mem_denote_iff_native p m input value

/-- The denotation is undefined exactly when every native budget has no return. -/
theorem Program.denote_eq_none_iff (p : Program Op regs out) (m : Model.{u, v, w} Op)
    (input : Bank (regs := regs) m) :
    p.denote m input = Part.none ↔ ∀ fuel, p.source.runFrom m fuel 0 input = none :=
  DenotationProofs.denote_eq_none_iff p m input

/-- An invariant maintained by a taken backedge at every header visit
forces the denotation to be undefined. -/
theorem Program.denote_eq_none_of_backedge_invariant (p : Program Op regs out)
    (m : Model.{u, v, w} Op) (input : Bank (regs := regs) m) (invariant : Bank (regs := regs) m → Prop)
    (initial : invariant (p.preheader.eval m input))
    (continues : ∀ old, invariant old → ∃ side next, p.step m old = .inr (side, next) ∧ invariant next) :
    p.denote m input = Part.none :=
  DenotationProofs.denote_eq_none_of_backedge_invariant p m input invariant initial continues

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges
