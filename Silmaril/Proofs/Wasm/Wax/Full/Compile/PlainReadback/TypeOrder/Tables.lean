module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Defs
import Mathlib.Data.List.Nodup

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder

open Silmaril.Wasm Silmaril.Wasm.Text.Core Validation Execution.Core
open Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder

variable {a b : List FuncType}

private theorem collect (xs acc : List FuncType) (h : acc.Nodup) :
    let ys := xs.foldl (fun seen f => if f ∈ seen then seen else seen ++ [f]) acc
    ys.Nodup ∧ ∀ f, f ∈ ys ↔ f ∈ acc ∨ f ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [h]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · rename_i hx
      exact ⟨(ih acc h).1, fun f => by rw [(ih acc h).2]; simp only [List.mem_cons]; grind⟩
    · rename_i hx
      have h' : (acc ++ [x]).Nodup := by simp [List.nodup_append, h]; grind
      exact ⟨(ih _ h').1, fun f => by rw [(ih _ h').2]; simp; tauto⟩

theorem members (xs : List FuncType) (f : FuncType) : f ∈ implicitTypes [] xs ↔ f ∈ xs := by
  simpa [implicitTypes, firstOccurrences] using (collect xs [] .nil).2 f

theorem schedules (same : ∀ f, f ∈ a ↔ f ∈ b) (hc : ∀ f ∈ a, Closed f)
    (hn : (implicitTypes [] a).length ≤ 2 ^ 32) :
    Tables (implicitTypes [] a) (implicitTypes [] b) := by
  have aux (xs : List FuncType) : (implicitTypes [] xs).Nodup ∧
      ∀ f, f ∈ implicitTypes [] xs ↔ f ∈ xs := by
    simpa [implicitTypes, firstOccurrences] using collect xs [] .nil
  exact ⟨(aux a).1, (List.perm_ext_iff_of_nodup (aux a).1 (aux b).1).mpr
    (fun f => by rw [(aux a).2, (aux b).2, same]), fun f hf => hc f ((aux a).2 f |>.mp hf), hn⟩

theorem reverse (h : Tables a b) : Tables b a :=
  ⟨h.perm.nodup h.unique, h.perm.symm, fun f hf => h.closed f (h.perm.mem_iff.mpr hf),
    h.perm.length_eq ▸ h.bound⟩

theorem slot_nat (h : Tables a b) {f : FuncType} (hf : f ∈ a) :
    (slot a f).toNat = a.idxOf f :=
  Nat.mod_eq_of_lt (lt_of_lt_of_le (List.idxOf_lt_length_of_mem hf) h.bound)

theorem move_slot (h : Tables a b) {f : FuncType} (hf : f ∈ a) :
    move a b (slot a f) = slot b f := by
  simp only [move, slot_nat h hf, List.getElem?_idxOf hf]

theorem lookup (h : Tables a b) (i : TypeIdx) : b[(move a b i).toNat]? = a[i.toNat]? := by
  unfold move
  cases hi : a[i.toNat]? with
  | none => exact List.getElem?_eq_none (h.perm.length_eq ▸ List.getElem?_eq_none_iff.mp hi)
  | some f =>
    have hf := h.perm.mem_iff.mp (List.mem_of_getElem? hi)
    exact (slot_nat (reverse h) hf).symm ▸ List.getElem?_idxOf hf

theorem inverse (h : Tables a b) (i : TypeIdx) : move b a (move a b i) = i := by
  unfold move
  have he := lookup h i
  unfold move at he
  rw [he]
  cases hi : a[i.toNat]? with
  | none => rfl
  | some f =>
    apply Idx.toNat_injective
    change (slot a f).toNat = _
    rw [slot_nat h (List.mem_of_getElem? hi)]
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    exact List.get_idxOf h.unique ⟨_, hlt⟩

private def allocated (f : FuncType) : DefType := .defn (liftRec (funcRec f)) 0

private theorem roll (n : Nat) {g : CRecType} (hg : g.Closed) : rollrt n g = g := by
  cases g with
  | group subs =>
    unfold rollrt
    exact congrArg Ty.group (subs.subst_closed _ (fun _ => rfl) hg)

private theorem alloc (hc : ∀ f ∈ a, Closed f) :
    allocTypes (a.map funcRec) = a.map allocated := by
  suffices ∀ acc : List DefType, (a.map funcRec).foldl (fun ds rt =>
      ds ++ (rolldt ds.length (liftRec rt)).map (·.substAll (ds.map .dt))) acc =
      acc ++ a.map allocated by simpa [allocTypes] using this []
  induction a with
  | nil => simp
  | cons f fs ih =>
    intro acc
    have hf := hc f (by simp)
    have hd : (allocated f).Closed := hf
    rw [List.map_cons, List.foldl_cons, ih (fun g hg => hc g (by simp [hg]))]
    have hr : rolldt acc.length (liftRec (funcRec f)) = [allocated f] := by
      rw [rolldt, roll _ hf]
      rfl
    rw [hr, List.map_cons, Ty.substAll_closed hd]
    simp

theorem allocated_lookup (h : Tables a b) (i : TypeIdx) :
    (allocTypes (b.map funcRec))[(move a b i).toNat]? =
      (allocTypes (a.map funcRec))[i.toNat]? := by
  rw [alloc h.closed, alloc (reverse h).closed, List.getElem?_map, List.getElem?_map, lookup h]

private theorem instHeap (h : Tables a b) (t : HeapType) :
    ({ types := allocTypes (b.map funcRec) } : ModuleInst).instHeap (Rename.heap (move a b) t) =
      ({ types := allocTypes (a.map funcRec) } : ModuleInst).instHeap t := by
  cases t with
  | abstract => rfl
  | typeIdx i =>
    simp only [ModuleInst.instHeap, Rename.heap, liftHeap, liftTypeIdx, Ty.substAll,
      Ty.subst, Subst.all, List.getElem?_map, allocated_lookup h]
    cases he : (allocTypes (a.map funcRec))[i.toNat]? with
    | some => rfl
    | none =>
      rw [alloc h.closed, List.getElem?_map] at he
      have hi := Option.map_eq_none_iff.mp he
      simp [move, hi]

theorem instantiated (h : Tables a b) (v : ValType) :
    ({ types := allocTypes (b.map funcRec) } : ModuleInst).instVal (Rename.val (move a b) v) =
      ({ types := allocTypes (a.map funcRec) } : ModuleInst).instVal v := by
  cases v with
  | num | vec => rfl
  | ref r => exact congrArg (fun t => Ty.refv (.ref r.nullable t)) (instHeap h r.heap)

theorem block (h : Tables a b) (t : BlockType) :
    ({ types := allocTypes (b.map funcRec) } : ModuleInst).blockType?
        (Rename.block (move a b) t) =
      ({ types := allocTypes (a.map funcRec) } : ModuleInst).blockType? t := by
  cases t with
  | empty => rfl
  | value v => simp only [Rename.block, ModuleInst.blockType?, instantiated h]
  | typeIdx i => simp only [Rename.block, ModuleInst.blockType?, allocated_lookup h]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder
