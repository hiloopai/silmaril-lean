module

public import Silmaril.SSA.Krishnaswami.Std.Model.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Sig.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Model.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Heap

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
/-- The actions of the standard signature, with their arguments and results. -/
abbrev asigD16 : ActSig.{0} := Ref.actSigOf sigD16 (base 𝔸)

/-- The step of each action. -/
noncomputable def stepD16 : (k : SEOpD16) → Ref.TyDen (base 𝔸) (sigD16.esrc k) → Heap 𝔸 →
    Option (Set (Res 𝔸 (Ref.TyDen (base 𝔸) (sigD16.etrg k) × Heap 𝔸)))
  | .read, l, w => (w.val l).map fun v => {Res.mk ∅ (v, w)}
  | .write, (l, v), w => if l ∈ w.dom then some {Res.mk ∅ (PUnit.unit, w.set l v)} else none
  | .alloc, v, w => some {o | ∃ l, l ∉ supp (𝔸 := 𝔸) w ∧ l ∉ supp (𝔸 := 𝔸) v ∧
      o = Res.mk {l} (l, w.set l v)}
  | .free, l, w => if l ∈ w.dom then some {Res.mk ∅ (PUnit.unit, w.erase l)} else none
  | .flip, _, w => some {o | o = Res.mk ∅ (Sum.inl PUnit.unit, w) ∨
      o = Res.mk ∅ (Sum.inr PUnit.unit, w)}

variable (𝔸) in
/-- The machine on heaps, over the standard signature. -/
noncomputable def machD16 : Machine 𝔸 (asigD16 𝔸) (Heap 𝔸) where
  step a w := stepD16 a.kind a.arg w

variable (𝔸) in
/-- The standard model. -/
@[reducible]
noncomputable def modelD16 : Ref.ModelD16 𝔸 sigD16 (Heap 𝔸) where
  base := base 𝔸
  pop := popD16
  pop_smul := pop_smulD16
  mach := machD16 𝔸
  flip := ⟨SEOpD16.flip, rfl, rfl⟩
  flip_step := fun _ _ => rfl
  loc := SBase.loc
  ofName := fun a => a
  ofName_smul := fun _ _ => rfl

/-! ## The steps -/

theorem step_readD16 (l : 𝔸) (w : Heap 𝔸) :
    (machD16 𝔸).step ⟨SEOpD16.read, l⟩ w =
      (w.val l).map fun v => ({Res.mk ∅ (v, w)} : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))) := rfl

theorem step_writeD16 (l : 𝔸) (v : Val 𝔸) (w : Heap 𝔸) :
    (machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ w =
      if l ∈ w.dom then some ({Res.mk ∅ (PUnit.unit, w.set l v)} : Set (Res 𝔸 (PUnit × Heap 𝔸)))
      else none := rfl

theorem step_allocD16 (v : Val 𝔸) (w : Heap 𝔸) :
    (machD16 𝔸).step ⟨SEOpD16.alloc, v⟩ w =
      some ({o | ∃ l, l ∉ supp (𝔸 := 𝔸) w ∧ l ∉ supp (𝔸 := 𝔸) v ∧
        o = Res.mk {l} (l, w.set l v)} : Set (Res 𝔸 (𝔸 × Heap 𝔸))) :=
  rfl

theorem step_freeD16 (l : 𝔸) (w : Heap 𝔸) :
    (machD16 𝔸).step ⟨SEOpD16.free, l⟩ w =
      if l ∈ w.dom then some ({Res.mk ∅ (PUnit.unit, w.erase l)} : Set (Res 𝔸 (PUnit × Heap 𝔸)))
      else none := rfl

theorem step_flip (t : PUnit) (w : Heap 𝔸) :
    (machD16 𝔸).step ⟨SEOpD16.flip, t⟩ w =
      some ({o | o = Res.mk ∅ (Sum.inl PUnit.unit, w) ∨ o = Res.mk ∅ (Sum.inr PUnit.unit, w)} :
        Set (Res 𝔸 ((PUnit ⊕ PUnit) × Heap 𝔸))) := rfl

/-- The steps of `read` and of `alloc` are those of the machine of `Model/HeapMachine.lean`. -/
theorem step_read_eqD16 (l : 𝔸) (w : Heap 𝔸) :
    (machD16 𝔸).step ⟨SEOpD16.read, l⟩ w = (heapMachine 𝔸).step ⟨HKind.read, l⟩ w := rfl

theorem step_alloc_eqD16 (v : Val 𝔸) (w : Heap 𝔸) :
    (machD16 𝔸).step ⟨SEOpD16.alloc, v⟩ w = (heapMachine 𝔸).step ⟨HKind.alloc, v⟩ w := rfl

end Std

end SSA
