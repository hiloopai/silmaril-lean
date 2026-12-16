module

public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.Institution
public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Heap.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Dialect.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ResourceMix.Path

/-! # The finite trace institution over all bulk subsets on a fixed base -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution

open Silmaril.Logic.Institution CategoryTheory

variable {I : Interface.{0, 0}} {T E : Type} {a b c : Bulk.Mask}

abbrev WordLetter (I : Interface.{0, 0}) (T E : Type) (a : Bulk.Mask) :=
  Letter (Extension.sum I (bulkAPI a)) T (E ⊕ bulkEvent T)

def widen (h : a ≤ b) : WordLetter I T E a → WordLetter I T E b
  | .env => .env
  | .call t (.inl x) r e => .call t (.inl x) r e
  | .call t (.inr x) r e => .call t (.inr (x.1, (Bulk.widen h).cmdMap x.2)) r e

theorem widen_id (h : a ≤ a) : (widen h : WordLetter I T E a → _) = id := by
  funext l
  rcases l with ⟨t, x | x, r, e⟩ | _ <;> rfl

theorem widen_comp (h : a ≤ b) (j : b ≤ c) (k : a ≤ c) :
    (widen j ∘ widen h : WordLetter I T E a → _) = widen k := by
  funext l
  rcases l with ⟨t, x | x, r, e⟩ | _ <;> rfl

def maskRoom (I : Interface.{0, 0}) (T E : Type) (m : Bulk.Mask) :=
  room (realize : Extension.Extended I (bulkAPI m) T E (bulkEvent T) ⥤ _)

def includeMask (h : a ≤ b) : maskRoom I T E a ⟶ maskRoom I T E b where
  sen := Sentence.map (widen h)
  mod := narrow h
  sat X p := by
    apply Proofs.transport (widen h) _ p
    rintro (⟨t, x | x, r, e | e⟩ | _) <;> rfl

def masks (I : Interface.{0, 0}) (T E : Type) : Bulk.Mask ⥤ Room where
  obj := maskRoom I T E
  map f := includeMask f.down
  map_id a := Room.hom_ext (by
    funext p
    change Sentence.map (widen (show a ≤ a from fun _ h => h)) p = p
    simp [Sentence.map, widen_id]; rfl) rfl
  map_comp f j := Room.hom_ext (by
    funext p
    change p.map (widen (f ≫ j).down) = (p.map (widen f.down)).map (widen j.down)
    simp [Sentence.map, List.map_map, widen_comp f.down j.down (f ≫ j).down]) rfl

theorem valid_widen (h : a ≤ b) (X : Extension.Extended I (bulkAPI b) T E (bulkEvent T))
    (p : Sentence (Extension.sum I (bulkAPI a)) T (E ⊕ bulkEvent T)) :
    Dialect.valid (realize.obj X) (p.map (widen h)) ↔
      Dialect.valid (realize.obj ((narrow h).obj X)) p :=
  (Dialect.valid_iff ..).trans (((includeMask h).sat X p).trans (Dialect.valid_iff ..).symm)

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution
