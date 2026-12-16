module

public import Silmaril.SSA.PowersetComparison.Pure.Thms
public import Silmaril.SSA.AssertionPowerset.HeapTheory.Thms
public import Silmaril.SSA.AssertionPowerset.Ghost.Thms

/-! Neel Krishnaswami's powerset note §7.4, C0. Reuse the same three
pure symbols and uniform finite syntax template as the tree result. -/

@[expose] public section

namespace Silmaril.SSA.PowersetComparison.Enumeration

open _root_.SSA AssertionPowerset AssertionCompleteness.Schema CategoryTheory

/-- Numerical interpretation used as a witness within larger model classes. -/
abbrev data : HeapTheory.Data where
  Base := Std.SBase
  loc := .loc
  val := .val
  base := Std.base ℕ
  POp := Symbol
  src := S.psrc
  trg := S.ptrg
  pop
    | .start => ↾naturalOp .start
    | .next => ↾naturalOp .next
    | .view => ↾naturalOp .view

/-- Standard finite-map heap operations, with a nondeterministic Boolean choice.
The template does not use any of them. -/
@[reducible] noncomputable def numeric : Spec data.State S where
  impl.base := data.base
  impl.pop := data.pop
  impl.eop
    | .read => data.spec.impl.eop .read
    | .write => data.spec.impl.eop .write
    | .alloc => data.spec.impl.eop .alloc
    | .free => data.spec.impl.eop .free
    | .ch => fun _ => Ghost.choose _
  contract
    | .read => data.spec.contract .read
    | .write => data.spec.contract .write
    | .alloc => data.spec.contract .alloc
    | .free => data.spec.contract .free
    | .ch => fun _ => ⟨Unit, fun _ => {SepAlg.emp}, fun _ _ => {SepAlg.emp}⟩

def spin : Reg S [] (.arr .unit) := .app (.fix .stoup (.snd .stoup)) .unit

/-- State types, primitive implementations and base data can all vary. -/
structure Interpretation where
  State : Type
  [sep : SepAlg State]
  spec : Spec State S

attribute [instance] Interpretation.sep

noncomputable abbrev witness : Interpretation := ⟨data.State, numeric⟩

/-- No assertion oracle or hypothesis about arithmetic in the equation. -/
def Valid (t : Template) (K : Interpretation → Prop) (n : ℕ) : Prop :=
  ∀ w, K w → w.spec.Equivalent (t.region n) spin (fun _ _ => Set.univ) (fun _ _ => Set.univ)

end Silmaril.SSA.PowersetComparison.Enumeration
