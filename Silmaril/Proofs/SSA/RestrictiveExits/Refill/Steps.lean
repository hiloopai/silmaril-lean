module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Evaluation
public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Kernel

/-! # Instrumenting the heap test without changing its enabled steps -/

@[expose] public section
namespace SSA.HeapTest.Refill

open Ref SSA.Std Nom SepAlg
variable {𝔸 X : Type} [DecidableEq 𝔸]

def liftStep (r : HeapTest.Step 𝔸 X) (f : Tape 𝔸 → X → Heap 𝔸 → Record 𝔸) : Step 𝔸 X :=
  fun B w x h => r B w.heap x h.heap ∧ h.log = f w x h.heap

def stay (r : HeapTest.Step 𝔸 X) := liftStep r fun w _ _ => w.log

def fresh : Step 𝔸 𝔸 := fun B w x h => B = {x} ∧ h = w

theorem tape_eq {w h : Tape 𝔸} (e : w.heap = h.heap) (f : w.log = h.log) : w = h := by
  cases w; cases h; cases e; cases f; rfl

theorem fresh_stay : fresh (𝔸 := 𝔸) = stay HeapTest.fresh := by
  ext B w x h
  exact ⟨fun ⟨e, j⟩ => ⟨⟨e, congrArg _ j⟩, congrArg _ j⟩,
    fun ⟨⟨e, j⟩, t⟩ => ⟨e, tape_eq j t⟩⟩

variable [Infinite 𝔸]
local notation "I" => model 𝔸

def change : (f : SEOp) → (I).ty (sig.esrc f) → (I).ty (sig.etrg f) → Record 𝔸 → Record 𝔸
  | .read, _, _, m | .write, _, _, m => m
  | .free, l, _, m => m.pop {l}
  | .alloc, _, l, m => m.push {l} none
  | .ch, _, _, m => m.tick

def act (f : SEOp) (a : (I).ty (sig.esrc f)) : Step 𝔸 ((I).ty (sig.etrg f)) :=
  liftStep (HeapTest.act f a) fun w x _ => change f a x w.log

variable [Nominal 𝔸 X]

def Flexible (P : Fam 𝔸 X (Heap 𝔸)) := ∃ x, ¬ (P.sat x).Subsingleton

noncomputable def takeIn (P : Fam 𝔸 X (Heap 𝔸)) : Step 𝔸 X :=
  liftStep (HeapTest.takeIn P) fun w _ h =>
    w.log.add (h.dom \ w.heap.dom) w.heap (Barrier P) (Flexible P)

def giveOut (P : Fam 𝔸 X (Heap 𝔸)) : Step 𝔸 X :=
  liftStep (HeapTest.giveOut P) fun w _ h => w.log.pop (w.heap.dom \ h.dom)

def see (P : Fam 𝔸 X (Heap 𝔸)) : Step 𝔸 X := stay (HeapTest.see P)

omit [Infinite 𝔸] in
theorem added {v w h : Heap 𝔸} (j : Join v w h) : h.dom \ w.dom = v.dom := by
  rw [Heap.join_dom j]
  ext
  simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun a => a.1.resolve_right a.2, fun a => ⟨.inl a, Heap.not_mem_right j a⟩⟩

end SSA.HeapTest.Refill
