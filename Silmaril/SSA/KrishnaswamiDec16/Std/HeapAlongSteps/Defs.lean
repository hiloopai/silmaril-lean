module

public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Model.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Par.GhostAlong.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/HeapAlongSteps.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The machine of threads -/

theorem mt_equivariantD16 : (modelD16 𝔸).Mt.Equivariant := Ref.ModelD16.mt_equivariant equivariantD16

theorem mt_noInventD16 : (modelD16 𝔸).Mt.NoInvent := Ref.ModelD16.mt_noInvent noInventD16 Heap.w1

/-- `read(l)`, as an action of the machine of threads. -/
abbrev readAD16 (l : 𝔸) : (modelD16 𝔸).sig.Act := ⟨.inl SEOpD16.read, l⟩

/-- `write(l, v)` -/
abbrev writeAD16 (l : 𝔸) (v : Val 𝔸) : (modelD16 𝔸).sig.Act := ⟨.inl SEOpD16.write, (l, v)⟩

/-- `alloc(v)` -/
abbrev allocAD16 (v : Val 𝔸) : (modelD16 𝔸).sig.Act := ⟨.inl SEOpD16.alloc, v⟩

/-- `free(l)` -/
abbrev freeAD16 (l : 𝔸) : (modelD16 𝔸).sig.Act := ⟨.inl SEOpD16.free, l⟩

/-- The step of an action of the model, in the machine of threads. -/
theorem mt_stepD16 (f : SEOpD16) (v : (asigD16 𝔸).Arg f) (w : Heap 𝔸) :
    (modelD16 𝔸).Mt.step ⟨.inl f, v⟩ w = (machD16 𝔸).step ⟨f, v⟩ w :=
  Machine.only_step_of (M := (machD16 𝔸).withGhost (Ref.TyDen (base 𝔸)))
    (𝒜 := Machine.TStepD16 𝔸 (asigD16 𝔸) (Ref.TyDen (base 𝔸)) (Heap 𝔸))
    (a := ActSig.Act.mk (S := (modelD16 𝔸).sig) (.inl f) v) trivial w

theorem supp_readAD16 (l : 𝔸) : supp (𝔸 := 𝔸) (readAD16 l) = {l} := by
  rw [ActSig.supp_act]
  exact supp_name l

theorem supp_freeAD16 (l : 𝔸) : supp (𝔸 := 𝔸) (freeAD16 l) = {l} := by
  rw [ActSig.supp_act]
  exact supp_name l

theorem supp_allocAD16 (v : Val 𝔸) : supp (𝔸 := 𝔸) (allocAD16 v) = supp v :=
  ActSig.supp_act _

theorem supp_writeAD16 (l : 𝔸) (v : Val 𝔸) : supp (𝔸 := 𝔸) (writeAD16 l v) = {l} ∪ supp v := by
  rw [ActSig.supp_act]
  exact (supp_prod l v).trans (by rw [supp_name])

end Std

end SSA
