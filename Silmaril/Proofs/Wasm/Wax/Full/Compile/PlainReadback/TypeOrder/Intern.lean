module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Tables
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder

open Silmaril.Wasm Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full.Bridge Silmaril.Wasm.Wax.Full.Resolve
open Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder

private theorem inject : Function.Injective toTargetFunc := by
  intro f g h
  have eq : entry f = entry g := by unfold entry; rw [h]
  have hf : toCoreRec (entry f) = .ok (funcRec f) := toCoreRec_eq_ok.mpr rfl
  have hg : toCoreRec (entry g) = .ok (funcRec g) := toCoreRec_eq_ok.mpr rfl
  rw [eq, hg] at hf
  simpa [funcRec] using hf.symm

private theorem find (a : List FuncType) (f : FuncType) (n : Nat) :
    ((a.map toTargetFunc).zipIdx n).find? (·.1 == toTargetFunc f) =
      if f ∈ a then some (toTargetFunc f, n + a.idxOf f) else none := by
  induction a generalizing n with
  | nil => simp
  | cons g gs ih =>
    by_cases h : g = f
    · subst g; simp
    · have ne := inject.ne h
      simp [ne, Ne.symm h, List.idxOf_cons_ne gs h, ih,
        Nat.add_assoc, Nat.add_comm 1]

private def state (pre added : List FuncType) : TypeUses :=
  ⟨(pre ++ added).length, ((pre ++ added).map toTargetFunc).zipIdx,
    (added.map toTargetFunc).toArray⟩

open Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder.Explicit

private theorem initial {pre : List FuncType} (hp : pre.Nodup) : seed pre = state pre [] := by
  suffices (seed pre).known = (pre.map toTargetFunc).zipIdx by
    simp only [state, List.append_nil]
    exact congrArg (fun ks => TypeUses.mk pre.length ks #[]) this
  induction pre using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre f ih =>
    have hn : f ∉ pre := by simp [List.nodup_append] at hp; grind
    have ha : (pre.map toTargetFunc).zipIdx.any (·.1 == toTargetFunc f) = false := by
      rw [← List.isSome_find?, find, ite_eq_right hn]; rfl
    specialize ih (List.nodup_append.mp hp).1
    simp only [seed, TypeUses.ofTypes] at ih ⊢
    simp [List.zipIdx_append, List.foldl_append, ih, ha]

private theorem bind_ok {α β : Type} (x : α) (k : α → Except String β) :
    (Except.ok x >>= k) = k x := rfl

private theorem pure_ok {α : Type} (x : α) : (pure x : Except String α) = .ok x := rfl

private theorem step (pre added : List FuncType) (f : FuncType) :
    let a := pre ++ added
    (internFuncType (toTargetFunc f)).run (state pre added) =
      .ok (a.idxOf f, state pre (if f ∈ a then added else added ++ [f])) := by
  simp only [internFuncType, StateT.run_bind, StateT.run_get, pure_ok, bind_ok]
  rw [show (state pre added).known = ((pre ++ added).map toTargetFunc).zipIdx from rfl, find]
  by_cases hn : f ∈ pre ++ added
  · simp only [ite_eq_left hn, Nat.zero_add]; rfl
  · rw [ite_eq_right hn, ite_eq_right hn, List.idxOf_eq_length hn]
    simp [state, List.zipIdx_append, StateT.run_set, pure_ok, Nat.add_assoc]

theorem mem_table (pre xs : List FuncType) (f : FuncType) :
    f ∈ table pre xs ↔ f ∈ pre ++ xs := by
  have hm := members xs f
  simp [implicitTypes] at hm
  simp [table, extra, implicitTypes, hm, funcRec]
  tauto

private theorem append_extra (pre xs : List FuncType) (f : FuncType) :
    extra pre (xs ++ [f]) =
      if f ∈ table pre xs then extra pre xs else extra pre xs ++ [f] := by
  have hm := members xs f
  simp [implicitTypes] at hm
  simp only [mem_table]
  have h : firstOccurrences (xs ++ [f]) =
      if f ∈ xs then firstOccurrences xs else firstOccurrences xs ++ [f] := by
    unfold firstOccurrences
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact if_congr hm rfl rfl
  by_cases hx : f ∈ xs <;> by_cases hp : f ∈ pre <;>
    simp [extra, implicitTypes, h, hx, hp, funcRec]

private theorem append_table (pre xs : List FuncType) (f : FuncType) :
    table pre (xs ++ [f]) =
      if f ∈ table pre xs then table pre xs else table pre xs ++ [f] := by
  change pre ++ extra pre (xs ++ [f]) = _
  rw [append_extra]
  split <;> simp [table]

private theorem distinct {pre : List FuncType} (hp : pre.Nodup) (xs : List FuncType) :
    (table pre xs).Nodup := by
  induction xs using List.reverseRecOn with
  | nil => simpa [table, extra, implicitTypes, firstOccurrences] using hp
  | append_singleton xs f ih =>
    rw [append_table]
    split
    · exact ih
    · simp [List.nodup_append, ih]; grind

theorem seeded {pre : List FuncType} (hp : pre.Nodup) (xs : List FuncType) :
    (xs.mapM (fun f => internFuncType (toTargetFunc f))).run (seed pre) =
      .ok (xs.map (table pre xs).idxOf, result pre xs) := by
  change _ = Except.ok (xs.map (table pre xs).idxOf, state pre (extra pre xs))
  induction xs using List.reverseRecOn with
  | nil => rw [initial hp]; rfl
  | append_singleton xs f ih =>
    let a := table pre xs
    rw [List.mapM_append, StateT.run_bind, ih, List.map_append, append_table, append_extra]
    simp only [List.mapM_cons, List.mapM_nil, StateT.run_bind, StateT.run_pure,
      bind_ok, step]
    change Except.ok (xs.map a.idxOf ++ [a.idxOf f],
      state pre (if f ∈ a then extra pre xs else extra pre xs ++ [f])) = _
    split
    · rfl
    · rename_i hn
      have keep : xs.map (a ++ [f]).idxOf = xs.map a.idxOf :=
        List.map_congr_left fun t ht =>
          List.idxOf_append_of_mem ((mem_table pre xs t).mpr (List.mem_append_right _ ht))
      rw [keep, List.map_singleton, List.idxOf_append_of_notMem hn, List.idxOf_cons_self,
        Nat.add_zero, List.idxOf_eq_length hn]

theorem fixed {pre : List FuncType} (hp : pre.Nodup) (xs ys : List FuncType)
    (i : TypeIdx) (hi : i.toNat < pre.length) :
    move (table pre xs) (table pre ys) i = i := by
  have hm : pre[i.toNat] ∈ pre := List.getElem_mem hi
  unfold move table
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  apply Idx.toNat_injective
  change (slot (pre ++ extra pre ys) pre[i.toNat]).toNat = _
  unfold slot
  rw [List.idxOf_append_of_mem hm, show pre.idxOf pre[i.toNat] = i.toNat from
    List.get_idxOf hp ⟨_, hi⟩]
  exact Nat.mod_eq_of_lt i.value.isLt

theorem correspondence {pre xs ys : List FuncType} (hp : pre.Nodup)
    (same : ∀ f, f ∈ pre ++ xs ↔ f ∈ pre ++ ys)
    (hc : ∀ f ∈ pre ++ xs, Closed f) (hn : (table pre xs).length ≤ 2 ^ 32) :
    let a := table pre xs
    let b := table pre ys
    Tables a b ∧
      (ys.mapM (fun f => internFuncType (toTargetFunc f))).run (seed pre) =
        .ok (ys.map (fun f => (move a b (slot a f)).toNat), result pre ys) := by
  have ht : Tables (table pre xs) (table pre ys) :=
    ⟨distinct hp xs, (List.perm_ext_iff_of_nodup (distinct hp xs) (distinct hp ys)).mpr
      (fun f => by rw [mem_table, mem_table, same]),
      fun f hf => hc f ((mem_table _ _ _).mp hf), hn⟩
  refine ⟨ht, ?_⟩
  rw [seeded hp]
  congr 2
  apply List.map_congr_left
  intro f hf
  have hb := (mem_table pre ys f).mpr (List.mem_append_right _ hf)
  rw [move_slot ht (ht.perm.mem_iff.mpr hb), slot_nat (reverse ht) hb]

theorem intern (xs : List FuncType) :
    let a := implicitTypes [] xs
    (xs.mapM (fun f => internFuncType (toTargetFunc f))).run (TypeUses.ofTypes 0 []) =
      .ok (xs.map a.idxOf, ⟨a.length, (a.map toTargetFunc).zipIdx, (a.map toTargetFunc).toArray⟩) :=
  seeded (pre := []) .nil xs

end Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder
