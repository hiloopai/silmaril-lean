module

public import Silmaril.SSA.AssertionIdeas.Loops.Thms

/-!
# Cell promotion in Neel Krishnaswami's original model (§5.9)

A block is a tree whose private address is inaccessible to values,
external effects and jumps. A jump can encode any incoming label and
its arguments. The source reads and writes a real cell, freeing it
at every final exit. The target substitutes values and threads an
extra parameter through the back edges.
-/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas.Promotion

open AssertionPowerset

inductive Block (L V X Y : Type) : Type 1
  | exit (y : Y)
  | jump (x : X)
  | read (next : V → Block L V X Y)
  | write (v : V) (next : Block L V X Y)
  | call {Z : Type} (f : Beh (Heap L V) Z) (next : Z → Block L V X Y)

variable {L V X Y : Type}

noncomputable def memory [DecidableEq L] (a : L) : Block L V X Y → Beh (Heap L V) (Y ⊕ X)
  | .exit y => seq (Heap.free a) fun _ => ret (.inl y)
  | .jump x => ret (.inr x)
  | .read k => seq (Heap.read a) fun w => memory a (k w)
  | .write w k => seq (Heap.write a w) fun _ => memory a k
  | .call f k => seq f fun z => memory a (k z)

noncomputable def promoted : Block L V X Y → V → Beh (Heap L V) (Y ⊕ (X × V))
  | .exit y, _ => ret (.inl y)
  | .jump x, w => ret (.inr (x, w))
  | .read k, w => promoted (k w) w
  | .write w k, _ => promoted k w
  | .call f k, w => seq f fun z => promoted (k z) w

/-- On every reached visible heap, check the exit or jump invariant.
External effects are strictly local *there*. They may allocate and
free visible cells. -/
inductive Checked (I : Post (Heap L V) (X × V)) (Q : Post (Heap L V) Y) :
    Block L V X Y → V → Heap L V → Prop
  | exit {y w h} : h ∈ Q y → Checked I Q (.exit y) w h
  | jump {x w h} : h ∈ I (x, w) → Checked I Q (.jump x) w h
  | read {k w h} : Checked I Q (k w) w h → Checked I Q (.read k) w h
  | write {k w v h} : Checked I Q k v h → Checked I Q (.write v k) w h
  | call {Z : Type} {f : Beh (Heap L V) Z} {k w h} :
      Exact {h} f → (∀ z g, Out f h z g → Checked I Q (k z) w g) → Checked I Q (.call f k) w h

noncomputable def allocated [DecidableEq L] (body : X → Block L V X Y) (x : X) (w : V) :
    Beh (Heap L V) Y :=
  seq (Heap.alloc w) fun a => dagger (fun t => memory a (body t)) x

noncomputable def parameterized (body : X → Block L V X Y) : X × V → Beh (Heap L V) Y :=
  dagger fun t => promoted (body t.1) t.2

end Silmaril.SSA.AssertionIdeas.Promotion
