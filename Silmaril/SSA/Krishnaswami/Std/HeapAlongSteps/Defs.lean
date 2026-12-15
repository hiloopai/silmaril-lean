module

public import Silmaril.SSA.Krishnaswami.Std.Model.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Mach.Thms
public import Silmaril.SSA.Krishnaswami.Ref.GhostLaws.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlongTwo.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlongHavoc.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/HeapAlongSteps.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The heap actions at the machine of threads of the standard model

What the heap rules of `equations.md` 4.7 and 4.8 along frames (`Std/HeapAlong.lean`) take
from the standard model: the steps of `read`, `write`, `alloc`, `free` at `(model 𝔸).Mt`, and
the steps of the ghost operations at the assertions of one cell.

* `set_eq_self`, `set_set`, `erase_set_eq`, `join_erase_single`, `of_join_single`,
  `room_of_dom_subset`: heaps.
* `readA`, `writeA`, `allocA`, `freeA`: the heap actions, as actions of the machine of threads.
  `step_read_iff`, `step_write_iff`, `step_alloc_iff`, `step_free_iff`: their steps.
* `ptF l v`, `ptAnyF l`, `ptValF l`: the families of `l ↦ v`, of `l ↦ −`, and of `x. l ↦ x`.
  `step_inhale_pt_iff`, `step_exhale_ptAny_iff`, `step_observe_ptVal_iff`, `step_new_iff`: the
  steps of the ghost operations at them.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `read(l)`, as an action of the machine of threads. -/
abbrev readA (l : 𝔸) : (model 𝔸).sig.Act := ⟨.inl SEOp.read, l⟩

/-- `write(l, v)` -/
abbrev writeA (l : 𝔸) (v : Val 𝔸) : (model 𝔸).sig.Act := ⟨.inl SEOp.write, (l, v)⟩

/-- `alloc(v)` -/
abbrev allocA (v : Val 𝔸) : (model 𝔸).sig.Act := ⟨.inl SEOp.alloc, v⟩

/-- `free(l)` -/
abbrev freeA (l : 𝔸) : (model 𝔸).sig.Act := ⟨.inl SEOp.free, l⟩

/-- `inhale`, as an action of the machine of threads. -/
noncomputable abbrev inhaleA (A : sig.Ty) (𝓟 : Fam 𝔸 ((model 𝔸).ty A) (Heap 𝔸)) :
    (model 𝔸).sig.Act :=
  inhA (asig 𝔸) (El := Ref.TyDen (base 𝔸)) A 𝓟

/-- `exhale` -/
noncomputable abbrev exhaleA (A : sig.Ty) (𝓟 : Fam 𝔸 ((model 𝔸).ty A) (Heap 𝔸)) :
    (model 𝔸).sig.Act :=
  exhA (asig 𝔸) (El := Ref.TyDen (base 𝔸)) A 𝓟

/-- `observe` -/
noncomputable abbrev observeA (A : sig.Ty) (𝓟 : Fam 𝔸 ((model 𝔸).ty A) (Heap 𝔸)) :
    (model 𝔸).sig.Act :=
  obsA (asig 𝔸) (El := Ref.TyDen (base 𝔸)) A 𝓟

variable (𝔸) in
/-- `new` -/
noncomputable abbrev newA' : (model 𝔸).sig.Act := newA 𝔸 (asig 𝔸) (Ref.TyDen (base 𝔸)) (Heap 𝔸)

/-! ## The assertions of one cell, as families -/

/-- `l ↦ v`, at the type `1`. -/
def ptF (l : 𝔸) (v : Val 𝔸) : Fam 𝔸 ((model 𝔸).ty .unit) (Heap 𝔸) where
  sat _ := {Heap.single l v}
  fs := ⟨insert l (supp v), fun π hπ _ => by
    show π • ({Heap.single l v} : Set (Heap 𝔸)) = {Heap.single l v}
    rw [Set.smul_set_singleton, Heap.smul_single, hπ l (by simp),
      smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha])]⟩

/-- `x. l ↦ x`, at the type of values. -/
def ptValF (l : 𝔸) : Fam 𝔸 ((model 𝔸).ty (.base .val)) (Heap 𝔸) where
  sat v := {Heap.single l v}
  fs := ⟨{l}, fun π hπ v => by
    show π • ({Heap.single l v} : Set (Heap 𝔸)) = {Heap.single l (π • v)}
    rw [Set.smul_set_singleton, Heap.smul_single, hπ l (by simp)]⟩

end Std

end SSA
