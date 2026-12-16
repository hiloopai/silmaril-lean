module

import Silmaril.Prelude.ValueFamily.Index

namespace Silmaril.ValueFamily.IndexExamples

structure Point where
  x : Nat
  y : Nat

abbrev Point.FieldFamily : Descriptor Point "field" := .mk

instance : FamilyClass (Descriptor Point "field") := .const _ (Fin 2) (fun _ => Nat)
instance : OrderedFamilyClass (Descriptor Point "field") where
  ordered _ := ⟨2, id, id, fun _ => rfl, fun _ => rfl⟩
instance : GetField Point Point.FieldFamily where
  project i p := if i.val = 0 then p.x else p.y
instance : Uniform Point.FieldFamily Nat := ⟨fun _ => rfl⟩

section
local instance : GetElem Point Nat Nat (fun _ i => i < 2) := fieldGetElem Point.FieldFamily

theorem bare_literal (p : Point) : p[0] = p.x ∧ p[1] = p.y := ⟨rfl, rfl⟩
theorem bare_fin (p : Point) (i : Fin 2) : p[i] = getField Point.FieldFamily i p := rfl
theorem bare_nat (p : Point) (i : Nat) (h : i < 2) : p[i]'h = p[(⟨i, h⟩ : Fin 2)] := rfl
theorem bare_out_of_bounds (p : Point) : p[2]? = none := rfl
#check_failure fun (p : Point) => p[2]
#check_failure fun (p : Point) (i : Fin 3) => p[i]
end

#check_failure fun (p : Point) => p[0]

/- A second interpretation of Point uses the same tags with different fibres. -/
abbrev stats : Descriptor Point "stats" := .mk

def statType : Nat → Type
  | 0 => Nat
  | _ + 1 => Bool

def stat : (i : Nat) → Point → statType i
  | 0, p => p.x + p.y
  | _ + 1, p => p.x == p.y

instance : FamilyClass (Descriptor Point "stats") := .const _ (Fin 2) (fun i => statType i.val)
instance : OrderedFamilyClass (Descriptor Point "stats") where
  ordered _ := ⟨2, Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
instance : GetField Point stats := ⟨fun i => stat i.val⟩

theorem stat_by_order (p : Point) : p[fieldAt stats (1 : Fin 2)] = p.x + p.y := rfl
theorem stat_by_tag (p : Point) : p[fieldKey stats (1 : Fin 2)] = (p.x == p.y) := rfl
theorem point_by_view (p : Point) : (fieldView Point.FieldFamily p)[1] = p.y := rfl
#check_failure fun (p : Point) => (fieldView stats p)[0]

/-- No uniformity is needed even when the ordinal is symbolic. -/
def readAt {Fam T : Type _} [FamilyClass Fam] [OrderedFamilyClass Fam] (F : Fam)
    [GetField T F] (x : T) (i : Fin (Ordered.count F)) : El F (fromFin F i) :=
  x[fieldAt F i]

theorem symbolic_stat (p : Point) (i : Fin 2) : readAt stats p i = stat i.rev.val p := rfl

theorem symbolic_uniform {Fam T α : Type _} [FamilyClass Fam] [OrderedFamilyClass Fam] (F : Fam)
    [GetField T F] [Uniform F α] (x : T) (i : Fin (Ordered.count F)) :
    HEq (fieldView F x)[i] (getField F (fromFin F i) x) :=
  getElem_fieldView F x i.val i.isLt

/-- A single projection suffices, even for an unordered family. -/
theorem single_projection {Fam T : Type _} (F : Fam) [Family F] (t : Tag F) [ProjectField T F t] (x : T) :
    x[fieldKey F t] = projectField F t x := rfl

/- Sized arrays. Different values of one descriptor type determine the index
   type, the bound and the payload type. Vector retains its own indexing. -/
structure Shape where
  elem : Type
  size : Nat

instance : FamilyClass Shape := ⟨fun s => Fin s.size, fun s _ => s.elem⟩
instance : OrderedFamilyClass Shape where
  ordered s := ⟨s.size, id, id, fun _ => rfl, fun _ => rfl⟩
instance (α : Type) (n : Nat) : GetField (Vector α n) (Shape.mk α n) := ⟨fun i xs => xs.get i⟩
instance (s : Shape) : Uniform s s.elem := ⟨fun _ => rfl⟩

theorem vector_view {α : Type} {n : Nat} (xs : Vector α n) (i : Fin n) :
    (fieldView (Shape.mk α n) xs)[i]'i.isLt = xs[i] := rfl
theorem nat_vector (xs : Vector Nat 3) (i : Fin 3) : readAt (Shape.mk Nat 3) xs i = xs[i] := rfl
theorem bool_vector (xs : Vector Bool 1) (i : Fin 1) : readAt (Shape.mk Bool 1) xs i = xs[i] := rfl
theorem empty_vector (xs : Vector Bool 0) : (fieldView (Shape.mk Bool 0) xs)[0]? = none := rfl

theorem array_fin (xs : Array Nat) (i : Fin xs.size) : xs[i] = xs[i.val] := rfl
theorem array_literal : (#[1, 2] : Array Nat)[1] = 2 := rfl

end Silmaril.ValueFamily.IndexExamples
