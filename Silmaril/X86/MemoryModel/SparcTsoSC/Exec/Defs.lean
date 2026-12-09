module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Ptso.Defs
public import Silmaril.X86.MemoryModel.SparcTsoFifoFootprint.Defs

/-!
# SC runs as footprint executions `Exec(c)`: definitions

The finite sequential fragment `SeqChain` of the language of Kavanagh–Brookes
(arXiv:1711.00931v4): `skip`, `x := e` for an atomic expression `e` (a value or a
location), `;`, and `if b then c₁ else c₂` for a boolean `b` built from literals and `¬`.
No `while`, no `∥`, and no binary operators or relations (they fork and join, so their
pomsets are not chains). Every `P_T` pomset of such a command is linear.

`eventLoc` is the location of an SC event (`none` for a fence); `retag` forgets the
thread identifier of an event (`PUnit`), which the single-thread footprint lifting uses.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC

open Silmaril.Semantics Silmaril.Semantics.SparcTso

universe u

variable {Tid Addr Val : Type u}

/-- Values and locations. -/
def VExp.Atomic : VExp Addr Val → Prop
  | .val _ | .var _ => True
  | .bin _ _ _ => False

/-- Literals under negations. -/
def BExp.Atomic : BExp Addr Val → Prop
  | .lit _ => True
  | .not b => BExp.Atomic b
  | .rel _ _ _ | .conn _ _ _ => False

/-- The finite sequential chain fragment. -/
def SeqChain : Cmd Addr Val → Prop
  | .skip => True
  | .assign _ e => VExp.Atomic e
  | .seq c₁ c₂ => SeqChain c₁ ∧ SeqChain c₂
  | .ite b c₁ c₂ => BExp.Atomic b ∧ SeqChain c₁ ∧ SeqChain c₂
  | .par _ _ | .whileDo _ _ => False

/-- The location of an SC event. -/
def eventLoc : Silmaril.Memory.Event Tid Addr Val → Option Addr
  | .load _ x _ | .store _ x _ => some x
  | .fence _ => none

/-- Forget the thread identifier. -/
def retag : Silmaril.Memory.Event Tid Addr Val → Silmaril.Memory.Event PUnit.{u + 1} Addr Val
  | .load _ x v => .load ⟨⟩ x v
  | .store _ x v => .store ⟨⟩ x v
  | .fence _ => .fence ⟨⟩

end Silmaril.X86.MemoryModel.SparcTsoSC
