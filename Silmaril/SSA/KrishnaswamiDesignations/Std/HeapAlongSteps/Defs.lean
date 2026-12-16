module

public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Mach.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/HeapAlongSteps.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The machine of threads -/

theorem mt_equivariant : (model 𝔸).Mt.Equivariant := Ref.Model.mt_equivariant equivariantD16

theorem mt_noInvent : (model 𝔸).Mt.NoInvent := Ref.Model.mt_noInvent noInventD16 Heap.w1

/-- `read(l)`, as an action of the machine of threads. -/
abbrev readA (l : 𝔸) : (model 𝔸).sig.Act := ⟨.inl SEOpD16.read, l⟩

/-- `write(l, v)` -/
abbrev writeA (l : 𝔸) (v : Val 𝔸) : (model 𝔸).sig.Act := ⟨.inl SEOpD16.write, (l, v)⟩

/-- `alloc(v)` -/
abbrev allocA (v : Val 𝔸) : (model 𝔸).sig.Act := ⟨.inl SEOpD16.alloc, v⟩

/-- `free(l)` -/
abbrev freeA (l : 𝔸) : (model 𝔸).sig.Act := ⟨.inl SEOpD16.free, l⟩

/-- The step of an action of the model, in the machine of threads. -/
theorem mt_step (f : SEOpD16) (v : (asigD16 𝔸).Arg f) (w : Heap 𝔸) :
    (model 𝔸).Mt.step ⟨.inl f, v⟩ w = (machD16 𝔸).step ⟨f, v⟩ w :=
  Machine.only_step_of (M := (machD16 𝔸).withGhost (Ref.TyDen (base 𝔸)))
    (𝒜 := Machine.TStepD16 𝔸 (asigD16 𝔸) (Ref.TyDen (base 𝔸)) (Heap 𝔸))
    (a := ActSig.Act.mk (S := (model 𝔸).sig) (.inl f) v) trivial w

theorem supp_readA (l : 𝔸) : supp (𝔸 := 𝔸) (readA l) = {l} := by
  rw [ActSig.supp_act]
  exact supp_name l

theorem supp_freeA (l : 𝔸) : supp (𝔸 := 𝔸) (freeA l) = {l} := by
  rw [ActSig.supp_act]
  exact supp_name l

theorem supp_allocA (v : Val 𝔸) : supp (𝔸 := 𝔸) (allocA v) = supp v :=
  ActSig.supp_act _

theorem supp_writeA (l : 𝔸) (v : Val 𝔸) : supp (𝔸 := 𝔸) (writeA l v) = {l} ∪ supp v := by
  rw [ActSig.supp_act]
  exact (supp_prod l v).trans (by rw [supp_name])

end SC.Std

end SSA.Designated
