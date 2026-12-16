module

public import Silmaril.SSA.HeapLocal.Frame.Defs

import Silmaril.Proofs.SSA.HeapLocal.Frame

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice SepAlg
variable {A : Type} [DecidableEq A] [Infinite A] {X Y : Obj A} {b : Bool}

theorem unframe (X : Obj A) (o : Out A X) (g : Heap A) :
    Out.bind (frame X o g) (fun p => Out.ok ∅ p.snd) = o :=
  Proofs.unframe X o g

theorem realises_unique {c : Global A X} {a d : T b X}
    (h : a.heap = d.heap) (ha : Realises c a) (hd : Realises c d) : a = d :=
  Proofs.realises_unique h ha hd

theorem onExtensions_join (a : T b X) {g w : Heap A} (h : Join a.heap g w) :
    onExtensions a w = frame X a.run g :=
  Proofs.onExtensions_join a h

theorem onExtensions_smul (π : FinPerm A) (a : T b X) (w : Heap A) :
    π • onExtensions a w = onExtensions (π • a) (π • w) :=
  Proofs.onExtensions_smul π a w

/-- A single finitely supported continuation may consult both the value and the new heap.
It must realise the given local arrow at each returned value. -/
theorem realises_extend {a : T b X} {c : Global A X} {k : StateK A X Y} {f : Hom X (T b Y)}
    (hc : Realises c a) (hk : ∀ x, Realises (k.at x) (f x)) :
    Realises (c.bind k) (extend f a) :=
  Proofs.realises_extend hc hk

/-- Every local computation has a canonical global realiser. -/
noncomputable def realise (a : T b X) : Global A X :=
  ⟨onExtensions a, ⟨supp a, fun π h w => by rw [onExtensions_smul, supp_supports a π h]⟩⟩

theorem realises_realise (a : T b X) : Realises (realise a) a :=
  fun _ hd => onExtensions_join a ⟨hd, rfl⟩

theorem realises_pure (b : Bool) (x : X) : Realises (Global.pure x) (HeapLocal.unit b X x) :=
  fun g _ => (frame_ok x g (Finset.disjoint_empty_left _)).symm

/-- Canonical realisers of an entire local continuation are jointly equivariant. -/
noncomputable def realiseK (f : Hom X (T b Y)) : StateK A X Y :=
  ⟨fun p => onExtensions (f p.2) p.1, FsFun.of_equivariant fun π p => by
    rw [onExtensions_smul, ← f.map_smul]
    rfl⟩

theorem realises_comp {a : T b X} {c : Global A X} (hc : Realises c a) (f : Hom X (T b Y)) :
    Realises (c.bind (realiseK f)) (extend f a) :=
  realises_extend hc fun x => realises_realise (f x)

theorem wp_iff (X : Obj A) (c : Global A X) (h : Heap A) :
    h ∈ wp X c ↔ ∃! a : T false X, a.heap = h ∧ Realises c a := by
  refine ⟨fun ⟨a, e, ha⟩ => ⟨a, ⟨e, ha⟩, fun _ hd => realises_unique (hd.1.trans e.symm) hd.2 ha⟩, ?_⟩
  exact fun ⟨a, ha, _⟩ => ⟨a, ha⟩

/-- With the canonical first realiser the two global functions agree everywhere. -/
theorem realise_bind (a : T b X) {k : StateK A X Y} {f : Hom X (T b Y)}
    (hk : ∀ x, Realises (k.at x) (f x)) :
    (realise a).bind k = realise (extend f a) :=
  Subtype.ext (funext (Proofs.canonical_bind a hk))

theorem realiseK_comp {Z : Obj A} (f : Hom X (T b Y)) (g : Hom Y (T b Z)) :
    (realiseK f).comp (realiseK g) = realiseK (f.comp (extend g)) :=
  Subtype.ext (funext fun p => Proofs.canonical_bind (f p.2) (k := realiseK g)
    (fun y => realises_realise (g y)) p.1)

theorem realiseK_injective : Function.Injective (realiseK (X := X) (Y := Y) (b := b)) := by
  intro f g e
  exact Hom.ext fun x => realises_unique ((f.map_fp x).trans (g.map_fp x).symm)
    (c := (realiseK f).at x) (realises_realise (f x)) (by rw [e]; exact realises_realise (g x))

end Silmaril.SSA.HeapLocal
