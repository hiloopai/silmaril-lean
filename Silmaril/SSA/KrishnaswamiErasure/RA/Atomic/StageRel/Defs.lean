module

public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyXThread.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.StageErase.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyLaws.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyThread.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageRel.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]

variable (𝔸 Fam) in
/-- **The erasure of the stage**: the memory is erased and the cells are kept; a view is current
for a memory with cells if it is current for the memory and has seen the start of each cell. -/
noncomputable def erasure : Erasure 𝔸 (StW 𝔸 Fam) (CMem 𝔸 Fam) where
  w1 := cmem_w1
  erase := eraseC
  erase_smul := eraseC_smul
  erase_join := eraseC_join
  join_of_erase := join_of_eraseC
  erase_split := eraseC_split
  erase_split_unique := eraseC_split_unique
  supp_erase := supp_eraseC
  Cur := CurC
  cur_mono := curC_mono
  cur_smul := curC_smul
  cur_emp := curC_emp
  cur_join := curC_join

/-- The designated things of the signature of the stage: `flip` and `Loc` of the standard
signature. -/
abbrev des : sig.BaseDes := ⟨⟨Sum.inl Std.SEOpD16.flip, rfl, rfl⟩, Std.SBase.loc⟩

/-- The designated names of the thread layer: `Tid` and `Lock` of the standard signature. -/
abbrev thrDes : sig.ThrDes := ⟨Std.SBase.tid, Std.SBase.lck⟩

variable (𝔸 Fam) in
/-- **The interpretation of the stage.**  The types and the values are those of the standard
model; the states are a heap and cells.  It has no machine: the machine of the stage is on
memories.  An `observe` may read a family that is kept when the cells are dropped. -/
@[reducible]
noncomputable def interp : Ref.Interpretation 𝔸 des (StW 𝔸 Fam) where
  base := Std.base 𝔸
  pop := Std.popD16
  pop_smul := Std.pop_smulD16
  ofName := fun a => a
  ofName_smul := fun _ _ => rfl
  Observable := fun _ 𝓟 => NoCell 𝓟

/-- The actions of the interpretation of the stage are those of the stage with the ghost kinds. -/
theorem interp_sig : (interp 𝔸 Fam).sig = gsigW 𝔸 Fam := rfl

variable {𝒩 : sig.ThrDes} (T : Ref.ThrModel (interp 𝔸 Fam) 𝒩) (app : Fam → Val 𝔸 → T.Fml)

/-- **The safety relation of the stage**: a holding is a view and a part with a memory and cells.
It is read by erasing the memory and keeping the cells.  The tree is safe if it is RA-safe on the
machine of the stage with the ghost step, with the four clauses. -/
noncomputable def aPart : Ref.SafeRel T :=
  Ref.xPart (erasure 𝔸 Fam) (machWC 𝔸 Fam) T (atFamW ((erasure 𝔸 Fam).semUp T.sem) app)

variable {T app}

/-! ## The laws -/

theorem aPart_knMono : (aPart T app).KnMono := Ref.xPart_knMono

theorem aPart_ret : (aPart T app).Ret := Ref.xPart_ret

theorem aPart_cons : (aPart T app).Cons := Ref.xPart_cons

/-- The frame law: the view grows on the machine of the stage. -/
theorem aPart_frame : (aPart T app).Frame := Ref.xPart_frame machWC_viewGrows

/-- Sequencing: the four clauses have the names of the part at their exits. -/
theorem aPart_seq : (aPart T app).Seq := Ref.xPart_seq atFam_names.ghost

/-- The loop law. -/
theorem aPart_loop : (aPart T app).Loop := Ref.xPart_loop atFam_names.ghost

/-- Forgetting names, where the formula of a family at a value is equivariant. -/
theorem aPart_forget
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    (aPart T app).Forget :=
  Ref.xPart_forget machWC_equivariant
    (atFam_equiv (Ref.semUp_smul_erasure (erasure 𝔸 Fam) T) happ).ghost
    (atFam_forget (Ref.semUp_smul_erasure (erasure 𝔸 Fam) T) happ).ghost

/-! ## The clauses of the thread formers -/

theorem aPart_fork : (aPart T app).Fork := Ref.xPart_fork

theorem aPart_join : (aPart T app).Join := Ref.xPart_join

theorem aPart_detach : (aPart T app).Detach := Ref.xPart_detach

theorem aPart_newlock {tot : Prop} : (aPart T app).Newlock tot := Ref.xPart_newlock

theorem aPart_acquire {tot : Prop} : (aPart T app).Acquire tot := Ref.xPart_acquire

theorem aPart_release {tot : Prop} : (aPart T app).Release tot := Ref.xPart_release

theorem aPart_destroy : (aPart T app).Destroy := Ref.xPart_destroy

end RAV.Atomic

end SSA.Designated
