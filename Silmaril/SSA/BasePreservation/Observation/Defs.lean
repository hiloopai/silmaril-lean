module

public import Silmaril.SSA.BaseStructure.Standard.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

/-!
# One-name replacement with a live observation

New S2 test for Neel Krishnaswami's *ssa-v2*, notes/lab-assertions.md §§4.9
and 6.1, with his unchanged heap contracts. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace SSA.BasePreservation.Observation

open Nom Ref SSA.Std BaseStructure.Standard

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

abbrev addr : sig.Ty := .base .loc
abbrev data : sig.Ty := .base .val
abbrev result : sig.Ty := .prod addr data

/-- The observation is functional at a fixed address. It returns the
contents of the cell, leaving the cell owned. -/
def peek : Assn (model N) (data :: addr :: Γ) :=
  ⟨fun γ => {w | w = Heap.single γ.1.2 γ.2}, fun π γ w h => by
    obtain rfl : w = Heap.single γ.1.2 γ.2 := h
    exact Heap.smul_single π _ _⟩

/-- Return the address and the observed value. Both escape, and the
cell remains live. -/
def sample (v : Tm sig .pure Γ data) : RTm (model N) Γ (.arr result) .reg :=
  .op .alloc v (.observe data peek (.app .stoup (.pair (.var (.s .z)) (.var .z))))

/-- The witness is the address. The heap and the pair are uniquely
determined given the witness and the original argument. -/
noncomputable def post (v : Tm sig .pure Γ data) : Assn (model N) (result :: addr :: Γ) :=
  (Assn.eqTop (.pair (.var .z) v.wk)).and (pt (.var .z) v.wk).wk

/-- Compare the real producer with the one-name specification statement. -/
noncomputable def equation (v : Tm sig .pure Γ data) : Judg (model N) (HeapTypicality.effects N) :=
  .eqReg (.arr result .top .one) (.slet (.lam (.app .stoup (.var .z))) (sample v))
    (statement .emp (post v) (.app .stoup (.var .z))) .emp

end SSA.BasePreservation.Observation
