module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Model.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Ref.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Model.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom SepAlg Heap

open scoped Pointwise

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
/-- The standard model. -/
@[reducible]
noncomputable def model : Ref.Model 𝔸 sigD16 (Heap 𝔸) where
  base := base 𝔸
  pop := popD16
  pop_smul := pop_smulD16
  mach := machD16 𝔸
  flip := ⟨SEOpD16.flip, rfl, rfl⟩
  flip_step := fun _ _ => rfl
  loc := SBase.loc
  ofName := fun a => a
  ofName_smul := fun _ _ => rfl

end SC.Std

end SSA.Interpreted
