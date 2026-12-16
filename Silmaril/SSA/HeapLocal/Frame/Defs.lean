module

public import Silmaril.SSA.HeapLocal.Global.Defs

/-! # Realisation by one uniform outcome for all frames, heap note §5.2 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X : Obj A} {b : Bool}

/-- The left-biased union is used only on disjoint heaps in the frame law. -/
def withFrame (X : Obj A) (g : Heap A) (x : X) : Out A (Heap A × X) :=
  Out.ok ∅ (Heap.union (X.fp x) g, x)

noncomputable def frame (X : Obj A) (o : Out A X) (g : Heap A) : Out A (Heap A × X) :=
  Out.bind o (withFrame X g)

def Realises (c : Global A X) (a : T b X) : Prop :=
  ∀ g, Disjoint a.heap.dom g.dom → c.val (a.heap.union g) = frame X a.run g

def wp (X : Obj A) (c : Global A X) : Set (Heap A) :=
  {h | ∃ a : T false X, a.heap = h ∧ Realises c a}

/-- Behaviour prescribed by the local result, undefined outside extensions of the input. -/
noncomputable def onExtensions (a : T b X) (w : Heap A) : Out A (Heap A × X) :=
  open Classical in
  if h : ∃ g, SepAlg.Join a.heap g w then frame X a.run h.choose else Out.fail

theorem withFrame_smul (X : Obj A) (g : Heap A) (π : FinPerm A) (x : X) :
    π • withFrame X g x = withFrame X (π • g) (π • x) := by
  simp [withFrame, Heap.smul_union]

theorem withFrame_support (X : Obj A) (g : Heap A) :
    FunSupports (↑(supp (𝔸 := A) g) : Set A) (withFrame X g) :=
  fun π h x => by rw [withFrame_smul, supp_supports g π h]

theorem frame_smul (X : Obj A) (o : Out A X) (g : Heap A) (π : FinPerm A) :
    π • frame X o g = frame X (π • o) (π • g) :=
  Out.bind_smul ⟨_, withFrame_support X g⟩ ⟨_, withFrame_support X (π • g)⟩ π (withFrame_smul X g π) o

theorem frame_ok {B : Finset A} (x : X) (g : Heap A) (h : Disjoint B (supp g)) :
    frame X (Out.ok B x) g = Out.ok B ((X.fp x).union g, x) := by
  rw [frame, Out.bind_ok (withFrame_support X g) h, withFrame, Out.hide_ok, Finset.union_empty]

@[simp] theorem frame_fail (X : Obj A) (g : Heap A) : frame X Out.fail g = Out.fail := rfl

theorem frame_hide {B : Finset A} (o : Out A X) (g : Heap A) (h : Disjoint B (supp g)) :
    frame X (Out.hide B o) g = Out.hide B (frame X o g) :=
  Out.bind_hide (withFrame_support X g) h o

end Silmaril.SSA.HeapLocal
