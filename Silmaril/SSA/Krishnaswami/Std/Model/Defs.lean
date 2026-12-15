module

public import Silmaril.SSA.Krishnaswami.Std.Sig.Thms
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Total.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Model.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The standard model: the machine on heaps (notes/concurrent/model.md 5.2)

The states are the heaps of `Model/Heap.lean`: finite maps from names to values.  The actions are
those of the standard signature.

* `Std.step`: the step of each action.  `read l` returns the value at `l`; `write (l, v)` stores `v`
  at `l`; `alloc v` makes a name that is not in the heap and not in `v`, and stores `v` there;
  `free l` takes `l` away.  `read`, `write` and `free` fault if `l` is not in the heap.  `ch` is the
  choice of a scheduler.
* `Std.mach`, `Std.sched`, `Std.model`: the machine, its scheduler, and the model, a `Ref.Model`.
* What model.md 5.2 asks of it, and the theorems of `Conc/` take as hypotheses:
  `Std.equivariant` (I8), `Std.noInvent` (I8), `Heap.w1` (W1), `Std.w2` (W2), `Std.localAct` (I9).

The machine of `Model/HeapMachine.lean` has the same steps.  It is over its own signature of
actions (`heapSig`), not over `actSigOf` of a `Sig`, and its results are in `Tick` and `Bool` where
a `Ref.Model` has `1` and `1 + 1`; so it is not the machine of a `Ref.Model`.  What is used from
that file: the operations on heaps and their laws, and what an outcome of `alloc` is (`alloc_mem`),
which is about a step with the same definition.
-/

@[expose] public section

namespace SSA

open Nom SepAlg Heap

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
/-- The actions of the standard signature, with their arguments and results. -/
abbrev asig : ActSig.{0} := Ref.actSigOf sig (base 𝔸)

/-- The step of each action. -/
noncomputable def step : (k : SEOp) → Ref.TyDen (base 𝔸) (sig.esrc k) → Heap 𝔸 →
    Option (Set (Res 𝔸 (Ref.TyDen (base 𝔸) (sig.etrg k) × Heap 𝔸)))
  | .read, l, w => (w.val l).map fun v => {Res.mk ∅ (v, w)}
  | .write, (l, v), w => if l ∈ w.dom then some {Res.mk ∅ (PUnit.unit, w.set l v)} else none
  | .alloc, v, w => some {o | ∃ l, l ∉ supp (𝔸 := 𝔸) w ∧ l ∉ supp (𝔸 := 𝔸) v ∧
      o = Res.mk {l} (l, w.set l v)}
  | .free, l, w => if l ∈ w.dom then some {Res.mk ∅ (PUnit.unit, w.erase l)} else none
  | .ch, _, w => some {o | o = Res.mk ∅ (Sum.inl PUnit.unit, w) ∨
      o = Res.mk ∅ (Sum.inr PUnit.unit, w)}

variable (𝔸) in
/-- The machine on heaps, over the standard signature. -/
noncomputable def mach : Machine 𝔸 (asig 𝔸) (Heap 𝔸) where
  step a w := step a.kind a.arg w

/-- The machine has a scheduler. -/
noncomputable def sched : (mach 𝔸).Sched where
  ch := ⟨SEOp.ch, PUnit.unit⟩
  l := Sum.inl PUnit.unit
  r := Sum.inr PUnit.unit
  ne := by intro h; cases h
  fix_ch := fun _ => rfl
  fix_res := fun _ b => by cases b <;> rfl
  step_eq := fun _ => rfl

variable (𝔸) in
/-- The standard model. -/
@[reducible]
noncomputable def model : Ref.Model 𝔸 sig (Heap 𝔸) where
  base := base 𝔸
  pop := pop
  pop_smul := pop_smul
  mach := mach 𝔸
  sched := sched
  loc := SBase.loc
  ofName := fun a => a
  ofName_smul := fun _ _ => rfl

/-! ## The steps -/

theorem step_read (l : 𝔸) (w : Heap 𝔸) :
    (mach 𝔸).step ⟨SEOp.read, l⟩ w =
      (w.val l).map fun v => ({Res.mk ∅ (v, w)} : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))) := rfl

theorem step_write (l : 𝔸) (v : Val 𝔸) (w : Heap 𝔸) :
    (mach 𝔸).step ⟨SEOp.write, (l, v)⟩ w =
      if l ∈ w.dom then some ({Res.mk ∅ (PUnit.unit, w.set l v)} : Set (Res 𝔸 (PUnit × Heap 𝔸)))
      else none := rfl

theorem step_alloc (v : Val 𝔸) (w : Heap 𝔸) :
    (mach 𝔸).step ⟨SEOp.alloc, v⟩ w =
      some ({o | ∃ l, l ∉ supp (𝔸 := 𝔸) w ∧ l ∉ supp (𝔸 := 𝔸) v ∧
        o = Res.mk {l} (l, w.set l v)} : Set (Res 𝔸 (𝔸 × Heap 𝔸))) :=
  rfl

theorem step_free (l : 𝔸) (w : Heap 𝔸) :
    (mach 𝔸).step ⟨SEOp.free, l⟩ w =
      if l ∈ w.dom then some ({Res.mk ∅ (PUnit.unit, w.erase l)} : Set (Res 𝔸 (PUnit × Heap 𝔸)))
      else none := rfl

theorem step_ch (t : PUnit) (w : Heap 𝔸) :
    (mach 𝔸).step ⟨SEOp.ch, t⟩ w =
      some ({o | o = Res.mk ∅ (Sum.inl PUnit.unit, w) ∨ o = Res.mk ∅ (Sum.inr PUnit.unit, w)} :
        Set (Res 𝔸 ((PUnit ⊕ PUnit) × Heap 𝔸))) := rfl

/-- The steps of `read` and of `alloc` are those of the machine of `Model/HeapMachine.lean`. -/
theorem step_read_eq (l : 𝔸) (w : Heap 𝔸) :
    (mach 𝔸).step ⟨SEOp.read, l⟩ w = (heapMachine 𝔸).step ⟨HKind.read, l⟩ w := rfl

theorem step_alloc_eq (v : Val 𝔸) (w : Heap 𝔸) :
    (mach 𝔸).step ⟨SEOp.alloc, v⟩ w = (heapMachine 𝔸).step ⟨HKind.alloc, v⟩ w := rfl

theorem supp_punit (u : PUnit.{1}) : supp (𝔸 := 𝔸) u = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun _ _ => rfl)

theorem supp_choice (b : PUnit.{1} ⊕ PUnit.{1}) : supp (𝔸 := 𝔸) b = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun _ _ => by cases b <;> rfl)

end Std

end SSA
