module

public import Silmaril.Prelude.Paged.Defs
import Silmaril.Prelude.BinTree.Thms
import Silmaril.Proofs.Prelude.Paged.Lists
import Init.Data.List.TakeDrop
import Init.Omega

/-! Proofs for `Silmaril.Prelude.Paged.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.Paged

open Silmaril

universe u

theorem LBTree.pos {α : Type u} : ∀ {n : Nat}, LBTree α n → 0 < n
  | _, .leaf _ => by decide
  | _, .node many _ _ => by omega

theorem PageTree.length_toList {α : Type u} : ∀ {n : Nat} (t : PageTree α n), t.toList.length = n
  | _, .empty => rfl
  | _, .tree t => LBTree.length_leaves t

theorem PageTree.ext_toList {α : Type u} : ∀ {n : Nat} (a b : PageTree α n), a.toList = b.toList → a = b
  | _, .empty, .empty, _ => rfl
  | _, .tree a, .tree b, h => by rw [LBTree.ext_leaves h]
  | _, .empty, .tree b, _ => absurd (LBTree.pos b) (by decide)
  | _, .tree a, .empty, _ => absurd (LBTree.pos a) (by decide)

variable {P : Type u} {width : Nat} [ByteView P width]

theorem cover (P : Type u) {width : Nat} [ByteView P width] (size : Nat) : size ≤ width * pageCount width size :=
  le_mul_ceil (ByteView.width_pos P) size

theorem length_flatMap_bytes : ∀ ps : List P, (ps.flatMap ByteView.bytes).length = width * ps.length
  | [] => rfl
  | p :: ps => by
    rw [List.flatMap_cons, List.length_append, ByteView.length_bytes, length_flatMap_bytes ps,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem padded_eq (x : PagedBytes P) :
    x.padded = x.toBytes ++ List.replicate (width * pageCount width x.size - x.size) 0 := by
  rw [PagedBytes.toBytes, ← x.zero_suffix]
  exact (List.take_append_drop _ _).symm

theorem length_padded (x : PagedBytes P) : x.padded.length = width * pageCount width x.size := by
  rw [PagedBytes.padded, length_flatMap_bytes, PagedBytes.pageList, PageTree.length_toList]

theorem length_toBytes (x : PagedBytes P) : x.toBytes.length = x.size := by
  rw [PagedBytes.toBytes, List.length_take, length_padded]
  exact Nat.min_eq_left (cover P x.size)

theorem pageList_ofBytes (bs : List UInt8) :
    (PagedBytes.ofBytes bs : PagedBytes P).pageList = (List.range (pageCount width bs.length)).map (PagedBytes.pageOf bs) :=
  PageTree.toList_ofFn _ _

theorem padded_ofBytes (bs : List UInt8) :
    (PagedBytes.ofBytes bs : PagedBytes P).padded =
      bs ++ List.replicate (width * pageCount width bs.length - bs.length) 0 := by
  rw [PagedBytes.padded, pageList_ofBytes]
  exact flatMap_pieces _ _ (ByteView.width_pos P) ByteView.bytes_ofBytes bs

theorem toBytes_ofBytes (bs : List UInt8) : (PagedBytes.ofBytes bs : PagedBytes P).toBytes = bs := by
  rw [PagedBytes.toBytes, padded_ofBytes]
  exact List.take_left' rfl

theorem ext {x y : PagedBytes P} (size : x.size = y.size) (pages : x.pageList = y.pageList) : x = y := by
  cases x with
  | mk xs xp xz =>
    cases y with
    | mk ys yp yz =>
      simp only at size
      subst size
      have := PageTree.ext_toList xp yp pages
      subst this; rfl

theorem bytes_injective : Function.Injective (ByteView.bytes (P := P)) := fun a b h => by
  rw [← ByteView.ofBytes_bytes a, h, ByteView.ofBytes_bytes]

theorem ofBytes_toBytes (x : PagedBytes P) : PagedBytes.ofBytes x.toBytes = x := by
  have size : (PagedBytes.ofBytes x.toBytes : PagedBytes P).size = x.size := length_toBytes x
  apply ext size
  suffices same : (PagedBytes.ofBytes x.toBytes : PagedBytes P).pageList.map ByteView.bytes =
      x.pageList.map ByteView.bytes by
    have h := congrArg (List.map (ByteView.ofBytes (P := P))) same
    simpa [List.map_map, Function.comp_def, ByteView.ofBytes_bytes] using h
  apply eq_of_flatten_eq (ByteView.width_pos P)
  · intro b m; obtain ⟨p, _, rfl⟩ := List.mem_map.mp m; exact ByteView.length_bytes p
  · intro b m; obtain ⟨p, _, rfl⟩ := List.mem_map.mp m; exact ByteView.length_bytes p
  rw [← List.flatMap_def, ← List.flatMap_def]
  show (PagedBytes.ofBytes x.toBytes : PagedBytes P).padded = x.padded
  rw [padded_ofBytes, length_toBytes, padded_eq]

end Silmaril.Proofs.Prelude.Paged
