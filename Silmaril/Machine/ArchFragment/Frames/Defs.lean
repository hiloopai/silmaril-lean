module

public import Silmaril.Machine.RegisterFrame.Thms

/-!
# Frames for register layouts: single cells and widening

Two register frames that `ArchFragment.Layout` builds on, beside `RegisterFrame.subset` of
`Machine/RegisterFrame`:

* `RegisterFrame.cell V`: a single value (a flags record, a control register) as a register
  file with one register, so that every register group of a layout is a register file;
* `RegisterFrame.widen V h`: the registers named by `P` among those named by `Q`, when `P`
  implies `Q`. This is how a smaller footprint sits inside a larger, common one.

`Frames/Thms.lean` shows that `widen` is coherent with `subset` (`subset_comp_widen`), that
widening is reflexive and transitive on the nose, and how `subset` puts registers back.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFrame

universe u v

/-- A single value as a register file with one register. -/
def cell (V : Type u) : RegisterFrame V (Unit → V) where
  get v _ := v
  put _ f := f ()
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

/-- The registers named by `P` among the registers named by `Q`, when `P` implies `Q`. -/
def widen {Reg : Type u} (V : Reg → Type v) {P Q : Reg → Prop} [DecidablePred P]
    (h : ∀ r, P r → Q r) :
    RegisterFrame (∀ r : {r // Q r}, V r) (∀ r : {r // P r}, V r) where
  get x r := x ⟨r.1, h r.1 r.2⟩
  put x y r := if hp : P r.1 then y ⟨r.1, hp⟩ else x r
  get_put x y := funext fun r => by simp [r.2]
  put_get x := funext fun r => by by_cases hp : P r.1 <;> simp [hp]
  put_put x y y' := funext fun r => by by_cases hp : P r.1 <;> simp [hp]

end Silmaril.Machine.RegisterFrame
