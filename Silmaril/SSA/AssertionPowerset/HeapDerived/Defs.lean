module

public import Silmaril.SSA.AssertionPowerset.Derived.Thms
public import Silmaril.SSA.AssertionPowerset.HeapRules.Thms
public import Silmaril.SSA.AssertionPowerset.Ghost.Thms

/-! # Known cells after heap instructions (§4.8) -/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.HeapTheory

open _root_.SSA
variable (D : Data)

/-- Each constructor names the cell established by one instruction.
The address after allocation and the value after a read depend on the result. -/
inductive Known : (f : Kind) → D.Input f → (D.Output f → D.Loc) → (D.Output f → D.Val) → Prop
  | read (l) : Known .read l (fun _ => l) id
  | write (l v) : Known .write (l, v) (fun _ => l) (fun _ => v)
  | alloc (v) : Known .alloc v id (fun _ => v)

abbrev Data.addr : D.sig.Ty := .base D.loc
abbrev Data.value : D.sig.Ty := .base D.val

/-- The read and jump from the opening two examples of the note. -/
def load {Γ : Ctx D.sig} (l : Tm D.sig .pure Γ D.addr) : Reg D.sig Γ (.arr D.value) :=
  .op Kind.read l (.app .stoup (.var .z))

end Silmaril.SSA.AssertionPowerset.HeapTheory
