module

public import Silmaril.SSA.ClosedPoolSafety.Standard.Thms

/-!
# Competing inhales in Neel Krishnaswami's standard model

A counterexample to the proposed all-runs reading of `nb` in
*ssa-v2*, notes/concurrent/lean.md §7 item 7(c)(xi). The argument of
`required` is a fresh location. The optional family offers either
the empty resource or the very same cell, tagged by its result.
-/

@[expose] public section

namespace SSA.ClosedPoolSafety.Conflict

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

noncomputable section

abbrev bit : sig.Ty := .sum .unit .unit
abbrev loc : sig.Ty := .base SBase.loc

def required : Assn (model 𝔸) [.unit, loc] where
  sat γ := {Heap.single (𝔸 := 𝔸) γ.1.2 (Val.num 0)}
  smul_mem := by
    rintro π ⟨⟨_, l⟩, _⟩ w rfl
    exact Heap.smul_single π l (Val.num 0)

def optional : Assn (model 𝔸) [bit, loc] where
  sat γ := {Sum.elim (fun _ => emp) (fun _ => Heap.single (𝔸 := 𝔸) γ.1.2 (Val.num 0)) γ.2}
  smul_mem := by
    rintro π ⟨⟨_, l⟩, b⟩ w rfl
    cases b
    · exact NomSepAlg.smul_emp π
    · exact Heap.smul_single π l (Val.num 0)

/-- Give back the required cell and return unit. -/
def takeCell : CTm (thr 𝔸) [.unit, loc] (.arr .unit) .reg :=
  .exhale .unit required.wk (.app .stoup .unit)

/-- Give back the optional resource before the required one. -/
def takeBoth : CTm (thr 𝔸) [bit, .unit, loc] (.arr .unit) .reg :=
  .exhale .unit (optional.ren Ren.wk.lift).wk takeCell.wk.wk

def requiredFirst : CTm (thr 𝔸) [loc] (.arr .unit) .reg :=
  .inhale .unit required (.inhale bit (optional.ren Ren.wk.lift) takeBoth)

def optionalFirst : CTm (thr 𝔸) [loc] (.arr .unit) .reg :=
  .inhale bit optional (.inhale .unit (required.ren Ren.wk.lift) (takeBoth.ren Ren.swap))

/-- Choose a fresh name and try the optional inhale first. -/
def program : CTm (thr 𝔸) [] (.arr .unit) .reg := .new optionalFirst

end
end SSA.ClosedPoolSafety.Conflict
