module

public import Silmaril.SSA.Krishnaswami.Model.Heap.Thms
public import Silmaril.SSA.Krishnaswami.Par.Nest.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/HeapMachine.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A model: a machine on heaps, with a scheduler (lab-assertions-par.md 10.7)

The actions are `read`, `write`, `alloc`, `free` and the choice of a scheduler.  A value is a
number or a name, so a heap may have a linked structure; `alloc` returns a name that is not
in the heap, in its domain or stored, and not in the value.  This machine has
all that the theorems on threads ask of a machine:

* `heap_equivariant`, `heap_noInvent`, and `Heap.w1`;
* `heapSched`: it has a scheduler;
* `heap_localAct`: every action of it is local, which is (I9).

`heap_inter_triple` is the rule of `par` for it and its ghost steps, with no hypothesis left
on the machine.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

/-- The result of an action that returns nothing. -/
inductive Tick
  | tick

instance (𝔸 : Type) : Nominal 𝔸 Tick := Nominal.discrete 𝔸 Tick

instance (𝔸 : Type) : Nominal 𝔸 Bool := Nominal.discrete 𝔸 Bool

/-- The kinds of action. -/
inductive HKind
  | read
  | write
  | alloc
  | free
  | ch

/-- The argument of each kind. -/
abbrev HArg (𝔸 : Type) : HKind → Type
  | .read => 𝔸
  | .write => 𝔸 × Val 𝔸
  | .alloc => Val 𝔸
  | .free => 𝔸
  | .ch => Tick

/-- The result of each kind. -/
abbrev HRet (𝔸 : Type) : HKind → Type
  | .read => Val 𝔸
  | .write => Tick
  | .alloc => 𝔸
  | .free => Tick
  | .ch => Bool

variable {𝔸 : Type} [DecidableEq 𝔸]

@[reducible] instance HArg.inst (k : HKind) : Nominal 𝔸 (HArg 𝔸 k) :=
  match k with
  | .read => inferInstanceAs (Nominal 𝔸 𝔸)
  | .write => inferInstanceAs (Nominal 𝔸 (𝔸 × Val 𝔸))
  | .alloc => inferInstanceAs (Nominal 𝔸 (Val 𝔸))
  | .free => inferInstanceAs (Nominal 𝔸 𝔸)
  | .ch => inferInstanceAs (Nominal 𝔸 Tick)

@[reducible] instance HRet.inst (k : HKind) : Nominal 𝔸 (HRet 𝔸 k) :=
  match k with
  | .read => inferInstanceAs (Nominal 𝔸 (Val 𝔸))
  | .write => inferInstanceAs (Nominal 𝔸 Tick)
  | .alloc => inferInstanceAs (Nominal 𝔸 𝔸)
  | .free => inferInstanceAs (Nominal 𝔸 Tick)
  | .ch => inferInstanceAs (Nominal 𝔸 Bool)

variable (𝔸) in
/-- The signature of the machine on heaps. -/
abbrev heapSig : ActSig.{0} where
  Kind := HKind
  Arg := HArg 𝔸
  Ret := HRet 𝔸

@[reducible] instance heapSig.instArg (k : (heapSig 𝔸).Kind) : Nominal 𝔸 ((heapSig 𝔸).Arg k) := HArg.inst k

@[reducible] instance heapSig.instRet (k : (heapSig 𝔸).Kind) : Nominal 𝔸 ((heapSig 𝔸).Ret k) := HRet.inst k

namespace Heap

/-- The heap with the value `v` at `l`. -/
def set (h : Heap 𝔸) (l : 𝔸) (v : Val 𝔸) : Heap 𝔸 :=
  ⟨insert l h.dom, fun a => if a = l then some v else h.val a, fun a => by
    by_cases e : a = l
    · simp [e]
    · simp [e, h.hdom a]⟩

@[simp] theorem set_dom (h : Heap 𝔸) (l : 𝔸) (v : Val 𝔸) : (h.set l v).dom = insert l h.dom :=
  rfl

theorem set_val (h : Heap 𝔸) (l : 𝔸) (v : Val 𝔸) (a : 𝔸) :
    (h.set l v).val a = if a = l then some v else h.val a := rfl

/-- The heap without the name `l`. -/
def erase (h : Heap 𝔸) (l : 𝔸) : Heap 𝔸 :=
  ⟨h.dom.erase l, fun a => if a = l then none else h.val a, fun a => by
    by_cases e : a = l
    · simp [e]
    · simp [e, h.hdom a]⟩

/-- The heap with one cell. -/
def single (l : 𝔸) (v : Val 𝔸) : Heap 𝔸 := Heap.empty.set l v

end Heap

open Heap

variable [Infinite 𝔸]

/-- The step of each kind of action. -/
noncomputable def hstep : (k : HKind) → HArg 𝔸 k → Heap 𝔸 →
    Option (Set (Res 𝔸 (HRet 𝔸 k × Heap 𝔸)))
  | .read, l, w => (w.val l).map fun v => {Res.mk ∅ (v, w)}
  | .write, (l, v), w => if l ∈ w.dom then some {Res.mk ∅ (Tick.tick, w.set l v)} else none
  | .alloc, v, w => some {o | ∃ l, l ∉ supp (𝔸 := 𝔸) w ∧ l ∉ supp (𝔸 := 𝔸) v ∧
      o = Res.mk {l} (l, w.set l v)}
  | .free, l, w => if l ∈ w.dom then some {Res.mk ∅ (Tick.tick, w.erase l)} else none
  | .ch, _, w => some {o | o = Res.mk ∅ (true, w) ∨ o = Res.mk ∅ (false, w)}

variable (𝔸) in
/-- The machine on heaps. -/
noncomputable def heapMachine : Machine 𝔸 (heapSig 𝔸) (Heap 𝔸) where
  step a w := hstep a.kind a.arg w

/-- The machine on heaps has a scheduler. -/
noncomputable def heapSched : (heapMachine 𝔸).Sched where
  ch := ⟨HKind.ch, Tick.tick⟩
  l := true
  r := false
  ne := by intro h; cases h
  fix_ch := fun _ => rfl
  fix_res := fun _ _ => rfl
  step_eq := fun _ => rfl

/-! ## An `inhale` is not local (lab-assertions-par.md 6.1) -/

instance (𝔸 : Type) : Nominal 𝔸 Unit := Nominal.discrete 𝔸 Unit

end SSA
