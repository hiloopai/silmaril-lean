module

public import Silmaril.SSA.NativeEquations.Exits
public import Silmaril.SSA.Isotope.LetIter.Categorical.Empty.Thms
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Thms

/-!
# Empty elimination in Neel Krishnaswami's calculus and native LetIter

The Boolean opcodes, their types and their purity flags are those of
Isotope's existing abort countermodel. Both terms call opcode `true`.
-/

@[expose] public section

namespace SSA.NativeEquations.Abort

open Silmaril.Isotope.LetIter
open Silmaril.Isotope.LetIter.Semantics.Categorical

abbrev S : Sig := requests (B := Empty) Bool (fun _ => .unit) (fun _ => .zero)

local instance : Silmaril.HasTy Bool (Silmaril.Ty Empty) := AbortCounterexample.signature.hasTy
local instance : Silmaril.HasEff Bool Bool := AbortCounterexample.signature.hasEff

/-- Both signatures have two effectful instructions of type 1 → 0. -/
theorem signature_agrees (f : Bool) :
    S.esrc f = .unit ∧ S.etrg f = .zero ∧
    Silmaril.instrSrc f = (Silmaril.Ty.unit : Silmaril.Ty Empty) ∧
    Silmaril.instrTrg f = (Silmaril.Ty.empty : Silmaril.Ty Empty) ∧
    Silmaril.instrEff f = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A sequencing flag chooses between the two spellings of empty elimination. -/
def source (sequence : Bool) : Tm S .imp [] .unit :=
  if sequence then .let_ (.eop true .unit) (.abort (.var .z)) else .abort (.eop true .unit)

def native (sequence : Bool) : LocallyNameless.Tm Empty Bool 0 :=
  if sequence then .let₁ (.op true .unit) (.abort (.bv 0)) else .abort (.op true .unit)

local notation "Γ₀" => (Silmaril.Isotope.Ctx.nil : Silmaril.Isotope.Ctx Empty (Silmaril.Ty Empty))

/-- Inherited equality sequences even an effectful empty scrutinee. The native
repair agrees on this pair. The historical exact equations separate it. -/
theorem separation {L : Ctx S} (x : Var L .unit) :
    Rgn.Eqv (send x (source false)) (send x (source true)) ∧
    LocallyNameless.AbortEquiv false Γ₀ .nil (native false) (native true) .unit ∧
    ¬ LocallyNameless.Equiv false Γ₀ .nil (native false) (native true) .unit :=
  ⟨(send_iff x).mpr (.abort_bind _), .sequence (.op .unit),
    AbortCounterexample.exact_abortSequence_unprovable⟩

end SSA.NativeEquations.Abort
