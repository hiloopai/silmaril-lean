module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Join
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Defs

public section

/-! # The hint join on unsorted hints

`detach_attach` (`Join`) asks for hints sorted by ordinal. The writer attaches a
function's metadata hints in the order the metadata lists them. `attachHints` reads the
hints only through `hintAt` (the hint at an ordinal) and through the multiset of
ordinals, so a list with distinct ordinals attaches as its sorted form `sortByIdx` does.
Detaching then gives the sorted form: the decoder's normal form `Norm.code` sorts hints in
the same way. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target

mutual
theorem attachInstr_congr {hs hs' : List (Nat × Hints Nat)} (hH : ∀ n, hintAt hs n = hintAt hs' n) :
    ∀ (i : BInstr) (n : Nat), attachInstr hs i n = attachInstr hs' i n
  | .block l t b, n => by simp only [attachInstr, hH, attachList_congr hH]
  | .loop l t b, n => by simp only [attachInstr, hH, attachList_congr hH]
  | .if l t a e, n => by simp only [attachInstr, hH, attachList_congr hH]
  | .tryTable l t cs b, n => by simp only [attachInstr, hH, attachList_congr hH]
  | .try l t b cs ca, n => by
      simp only [attachInstr, hH, attachList_congr hH, attachCatches_congr hH, attachOpt_congr hH]
  | .hinted h j, n => by simp only [attachInstr, attachInstr_congr hH j n]
  | .unreachable, n | .nop, n | .throw _, n | .throwRef, n | .contNew _, n | .contBind _ _, n
  | .suspend _, n | .resume _ _, n | .resumeThrow _ _ _, n | .resumeThrowRef _ _, n
  | .switch _ _, n | .br _, n | .brIf _, n | .brTable _ _, n | .brOnNull _, n
  | .brOnNonNull _, n | .brOnCast _ _ _, n | .brOnCastFail _ _ _, n | .brOnCastDescEq _ _ _, n
  | .brOnCastDescEqFail _ _ _, n | .return, n | .call _, n | .callRef _, n
  | .callIndirect _ _, n | .returnCall _, n | .returnCallRef _, n
  | .returnCallIndirect _ _, n | .drop, n | .select _, n | .localGet _, n | .localSet _, n
  | .localTee _, n | .globalGet _, n | .globalSet _, n | .load _ _ _, n | .loadS _ _ _ _ _, n
  | .store _ _ _, n | .storeS _ _ _ _, n | .atomic _ _ _, n | .atomicFence, n
  | .memorySize _, n | .memoryGrow _, n | .memoryFill _, n | .memoryCopy _ _, n
  | .memoryInit _ _, n | .dataDrop _, n | .tableGet _, n | .tableSet _, n | .tableSize _, n
  | .tableGrow _, n | .tableFill _, n | .tableCopy _ _, n | .tableInit _ _, n | .elemDrop _, n
  | .refNull _, n | .refFunc _, n | .refIsNull, n | .refAsNonNull, n | .refEq, n
  | .refTest _, n | .refCast _, n | .refCastDescEq _, n | .refGetDesc _, n | .structNew _, n
  | .structNewDefault _, n | .structNewDesc _, n | .structNewDefaultDesc _, n
  | .structGet _ _ _, n | .structSet _ _, n | .arrayNew _, n | .arrayNewDefault _, n
  | .arrayNewFixed _ _, n | .arrayNewData _ _, n | .arrayNewElem _ _, n | .arrayGet _ _, n
  | .arraySet _, n | .arrayLen, n | .arrayFill _, n | .arrayCopy _ _, n | .arrayInitData _ _, n
  | .arrayInitElem _ _, n | .refI31, n | .i31Get _, n | .const _, n | .binOp _, n | .unOp _, n
  | .add128, n | .sub128, n | .mulWide _, n | .vecConst _, n | .vecUnOp _, n | .vecBinOp _, n
  | .vecTest _, n | .vecShift _, n | .vecBitmask _, n | .vecTernOp _, n | .vecBitselect, n
  | .vecLoad _ _ _, n | .vecStore _ _, n | .vecLoadLane _ _ _ _, n | .vecStoreLane _ _ _ _, n
  | .vecLoadSplat _ _ _, n | .vecExtract _ _ _, n | .vecReplace _ _, n | .vecSplat _, n
  | .vecShuffle _, n | .i32WrapI64, n | .i64ExtendI32 _, n | .f32DemoteF64, n
  | .f64PromoteF32, n | .externConvertAny, n | .anyConvertExtern, n => by
      simp only [attachInstr, hH]
theorem attachList_congr {hs hs' : List (Nat × Hints Nat)} (hH : ∀ n, hintAt hs n = hintAt hs' n) :
    ∀ (l : List BInstr) (n : Nat), attachList hs l n = attachList hs' l n
  | [], n => rfl
  | i :: is, n => by simp only [attachList, attachInstr_congr hH i n, attachList_congr hH is]
theorem attachCatches_congr {hs hs' : List (Nat × Hints Nat)}
    (hH : ∀ n, hintAt hs n = hintAt hs' n) :
    ∀ (cs : List (Nat × List BInstr)) (n : Nat), attachCatches hs cs n = attachCatches hs' cs n
  | [], n => rfl
  | (t, b) :: cs, n => by
      simp only [attachCatches, attachList_congr hH b n, attachCatches_congr hH cs]
theorem attachOpt_congr {hs hs' : List (Nat × Hints Nat)} (hH : ∀ n, hintAt hs n = hintAt hs' n) :
    ∀ (o : Option (List BInstr)) (n : Nat), attachOpt hs o n = attachOpt hs' o n
  | none, n => rfl
  | some b, n => by simp only [attachOpt, attachList_congr hH b n]
end

/-- With distinct keys, `find?` by key does not see the order of a list. -/
theorem find?_key_perm {α : Type} {l l' : List (Nat × α)} (hp : l.Perm l')
    (hd : (l.map (·.1)).Nodup) (n : Nat) :
    l.find? (·.1 == n) = l'.find? (·.1 == n) := by
  have hd' : (l'.map (·.1)).Nodup := (hp.map _).nodup_iff.mp hd
  have key : ∀ m : List (Nat × α), (m.map (·.1)).Nodup → ∀ x ∈ m, x.1 = n →
      m.find? (·.1 == n) = some x := by
    intro m hm x hx hxn
    induction m with
    | nil => simp at hx
    | cons y m ih =>
      simp only [List.map_cons, List.nodup_cons] at hm
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [hxn]
      · have hy : y.1 ≠ n := fun h => hm.1 (List.mem_map.mpr ⟨x, hx, by rw [hxn, h]⟩)
        simp [hy, ih hm.2 hx]
  cases h : l.find? (·.1 == n) with
  | none =>
    cases h' : l'.find? (·.1 == n) with
    | none => rfl
    | some x =>
      have hx := List.mem_of_find?_eq_some h'
      have hxn : x.1 = n := by simpa using List.find?_some h'
      rw [key l hd x (hp.mem_iff.mpr hx) hxn] at h
      cases h
  | some x =>
    have hx := List.mem_of_find?_eq_some h
    have hxn : x.1 = n := by simpa using List.find?_some h
    exact (key l' hd' x (hp.mem_iff.mp hx) hxn).symm

theorem sortByIdx_perm {α : Type} (l : List (Nat × α)) : (sortByIdx l).Perm l :=
  List.mergeSort_perm _ _

theorem hintsSorted_sortByIdx {hs : List (Nat × Hints Nat)} (hd : (hs.map (·.1)).Nodup) :
    HintsSorted (sortByIdx hs) := by
  have hle : (sortByIdx hs).Pairwise fun a b => a.1 ≤ b.1 :=
    (List.pairwise_mergeSort (le := fun a b => decide (a.1 ≤ b.1))
      (fun a b c hab hbc => by simp at *; omega) (fun a b => by simp; omega) hs).imp
      fun h => by simpa using h
  have hd' : ((sortByIdx hs).map (·.1)).Nodup := ((sortByIdx_perm hs).map _).nodup_iff.mpr hd
  have hne : (sortByIdx hs).Pairwise fun a b => a.1 ≠ b.1 := List.pairwise_map.mp hd'
  exact (hle.and hne).imp fun ⟨h₁, h₂⟩ => by omega

theorem eraseDups_eq_self : ∀ {l : List Nat}, l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | a :: as, h => by
    rw [List.nodup_cons] at h
    rw [List.eraseDups_cons]
    have : (as.filter fun b => !b == a) = as :=
      List.filter_eq_self.mpr (fun b hb => by
        have : b ≠ a := fun e => h.1 (e ▸ hb)
        simp [this])
    rw [this, eraseDups_eq_self h.2]
termination_by l => l.length

/-- Hints with distinct ordinals attach as their sorted form does. -/
theorem attachHints_sortByIdx {hs : List (Nat × Hints Nat)} (hd : (hs.map (·.1)).Nodup)
    (b : List BInstr) : attachHints hs b = attachHints (sortByIdx hs) b := by
  have hH : ∀ n, hintAt hs n = hintAt (sortByIdx hs) n := fun n => by
    simp only [hintAt, find?_key_perm (sortByIdx_perm hs).symm hd n]
  have hp : (hs.map (·.1)).Perm ((sortByIdx hs).map (·.1)) := ((sortByIdx_perm hs).map _).symm
  unfold attachHints
  rw [attachList_congr hH b 0]
  rcases attachList (sortByIdx hs) b 0 with ⟨b', count⟩
  have hany : ((hs.map (·.1)).any fun x => decide (x ≥ count)) =
      (((sortByIdx hs).map (·.1)).any fun x => decide (x ≥ count)) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, List.any_eq_true]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hp.mem_iff.mp hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hp.mem_iff.mpr hx, h⟩⟩
  simp only [hany, eraseDups_eq_self hd, eraseDups_eq_self (hp.nodup_iff.mp hd), hp.length_eq]

/-- **The hint join on unsorted hints.** Attaching hints with distinct ordinals to a
hint-free body and detaching them gives the body and the hints sorted by ordinal. -/
theorem detach_attach_sortByIdx {hs : List (Nat × Hints Nat)} (hd : (hs.map (·.1)).Nodup)
    {b b' : List BInstr} (hb : HintFree.list b = true) (h : attachHints hs b = .ok b') :
    detachHints b' = (b, sortByIdx hs) :=
  detach_attach (hintsSorted_sortByIdx hd) hb (attachHints_sortByIdx hd b ▸ h)

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode
