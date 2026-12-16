module

public import Silmaril.SSA.NativeEquations.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Complete.Example.Thms

/-!
# Moving an effectful let across a lexical table

Neel Krishnaswami's where-let equation, compared on the exact two-label
table of Isotope's existing entry-let obstruction.
-/

@[expose] public section

namespace SSA.NativeEquations.Entry

open Silmaril.Isotope.LambdaSSA.Region.SequencingObstruction (Instruction)
open Silmaril.Isotope.LambdaSSA.Region.Paper.EntryLetObstruction
  (U flatRequest movedRequest blocks)
open Silmaril.Isotope

abbrev S : Sig := requests (B := Empty) Instruction (fun _ => .unit) (fun _ => .unit)

theorem signature_agrees (f : Instruction) :
    S.esrc f = .unit ∧ S.etrg f = .unit ∧
    Silmaril.instrSrc f = U ∧ Silmaril.instrTrg f = U := ⟨rfl, rfl, rfl, rfl⟩

/-- The ordered local labels forward the argument 0 → 1 → 2 (outward). -/
def table : Blocks S [.unit] [.unit] [.unit, .unit]
  | _, .z => .br (.s .z) (.var .z)
  | _, .s .z => .br (.s (.s .z)) (.var .z)

/-- Check the local transfers and payload slots against the native table. -/
theorem edges :
    table .z = .br (.s .z) (.var .z) ∧ blocks 0 = .br 1 (.var 0) ∧
    table (.s .z) = .br (.s (.s .z)) (.var .z) ∧ blocks 1 = .br 2 (.var 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

def request : Tm S .imp [.unit] .unit := .eop Instruction.tick (.var .z)

def flat : Rgn S [.unit] [.unit] :=
  .wh [.unit, .unit] (.let_ request (.br .z (.var .z))) table

def moved : Rgn S [.unit] [.unit] :=
  .let_ request (.wh [.unit, .unit] (.br .z (.var .z))
    fun _ x => (table x).ren Ren.wk.lift)

/-- The complete relation and inherited equality move the request.
The legacy Paper relation distinguishes these exactly typed regions. -/
theorem separation :
    Rgn.Eqv flat moved ∧ LambdaSSA.Complete.Eqv [U] flatRequest movedRequest [U] ∧
    ¬ LambdaSSA.Region.Paper.Eqv [U] flatRequest movedRequest [U] :=
  ⟨Rgn.wh_let _ _ _, Quotient.exact LambdaSSA.Complete.Example.ofRegion_flat_eq_moved,
    LambdaSSA.Complete.Example.not_paper_eqv⟩

end SSA.NativeEquations.Entry
