module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Model.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Model.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg Heap

open scoped Pointwise

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The designated things of the standard signature: `flip` and `Loc`. -/
abbrev des : sigD16.BaseDes := ⟨⟨SEOpD16.flip, rfl, rfl⟩, SBase.loc⟩

/-- The designated names of the thread layer of the standard signature: `Tid` and `Lock`. -/
abbrev thrDes : sigD16.ThrDes := ⟨SBase.tid, SBase.lck⟩

variable (𝔸) in
/-- The standard model. -/
@[reducible]
noncomputable def model : Ref.Model 𝔸 des (Heap 𝔸) where
  base := base 𝔸
  pop := popD16
  pop_smul := pop_smulD16
  mach := machD16 𝔸
  flip_step := fun _ _ => rfl
  ofName := fun a => a
  ofName_smul := fun _ _ => rfl

end SC.Std

end SSA.Designated
