module

public import Silmaril.SSA.HeapLocal.Frame.Thms

/-! # Sequencing independent global computations, heap note §§5.1, 5.3 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice

variable {A U V W : Type} [DecidableEq A] [Infinite A]
  [Nominal A U] [Nominal A V] [Nominal A W]

/-- Keep the result of the first computation in scope while running the second. -/
def collect (t : U → V → W) (x : U) (p : Heap A × V) : Out A (Heap A × W) :=
  Out.ok ∅ (p.1, t x p.2)

theorem collect_smul {t : U → V → W} (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y))
    (π : FinPerm A) (x : U) (p : Heap A × V) :
    π • collect t x p = collect t (π • x) (π • p) := by
  simp [collect, ht]

theorem collect_support {t : U → V → W} (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y))
    (x : U) : FunSupports (↑(supp (𝔸 := A) x) : Set A) (collect (A := A) t x) :=
  fun π h p => by rw [collect_smul ht, supp_supports x π h]

noncomputable def next (d : Global A V) (t : U → V → W) (p : Heap A × U) : Out A (Heap A × W) :=
  Out.bind (d.val p.1) (collect t p.2)

theorem next_support {t : U → V → W} (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y))
    {d : Global A V} {s : Finset A} (hs : FunSupports (↑s : Set A) d.val) :
    FunSupports (↑s : Set A) (next d t) := fun π h p => by
  rw [next, Out.bind_smul ⟨_, collect_support ht p.2⟩ ⟨_, collect_support ht (π • p.2)⟩ π
    (collect_smul ht π p.2), hs π h]; rfl

noncomputable def seq (c : Global A U) (d : Global A V) (t : U → V → W)
    (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y)) : Global A W :=
  c.bind ⟨next d t, ⟨_, next_support ht d.property.choose_spec⟩⟩

noncomputable def leftFirst (c : Global A U) (d : Global A V) : Global A (U × V) :=
  seq c d Prod.mk fun _ _ _ => rfl

noncomputable def rightFirst (c : Global A U) (d : Global A V) : Global A (U × V) :=
  seq d c (fun y x => (x, y)) fun _ _ _ => rfl

variable {X Y : Obj A}

/-- Global results use the ordinary product. Forget only the compatibility witness
and the redundant joint footprint of the separating pair. -/
def forgetPair (w : Heap A × tensor X Y) : Out A (Heap A × (X × Y)) :=
  Out.ok ∅ (w.1, (w.2.fst, w.2.snd))

noncomputable def framePair (o : Out A (tensor X Y)) (g : Heap A) : Out A (Heap A × (X × Y)) :=
  Out.bind (frame (tensor X Y) o g) forgetPair

end Silmaril.SSA.HeapLocal
