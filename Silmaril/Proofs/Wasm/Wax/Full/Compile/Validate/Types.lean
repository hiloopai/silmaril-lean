module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Types.Defs

public section

/-! # Extension type-definition rules: checker proofs -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem checkDescriptorClause_iff {base : Nat} {g : Array BSubType} {i : Nat} {s : BSubType} :
    checkDescriptorClause base g i s = true ↔ DescriptorClauseOk base g i s := by
  unfold checkDescriptorClause
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hst, hd⟩, hb⟩
    refine ⟨fun h => ?_, fun y hy => ?_, fun x hx => ?_⟩
    · rcases hst with h' | h'
      · simp_all
      · exact h'
    · rw [hy] at hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨hle, hm⟩ := hd
      split at hm
      · rename_i d hdg
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        exact ⟨d, hle, hdg, hm.1, hm.2⟩
      · simp at hm
    · rw [hx] at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨hle, hlt⟩, hm⟩ := hb
      split at hm
      · rename_i d hdg
        simp only [beq_iff_eq] at hm
        exact ⟨d, hle, hlt, hdg, hm⟩
      · simp at hm
  · rintro ⟨hst, hd, hb⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases h : (s.descriptor.isSome || s.describes.isSome) = true
      · exact .inr (hst h)
      · simp only [Bool.not_eq_true] at h; exact .inl h
    · cases hy : s.descriptor with
      | none => rfl
      | some y =>
        obtain ⟨d, hle, hdg, h1, h2⟩ := hd y hy
        simp [hle, hdg, h1, h2]
    · cases hx : s.describes with
      | none => rfl
      | some x =>
        obtain ⟨d, hle, hlt, hdg, h1⟩ := hb x hx
        simp [hle, hlt, hdg, h1]

theorem checkRecGroupDescriptors_iff {base : Nat} {g : Array BSubType} :
    checkRecGroupDescriptors base g = true ↔ RecGroupDescriptorsOk base g := by
  simp only [checkRecGroupDescriptors, List.all_eq_true, List.mem_finRange, true_implies,
    checkDescriptorClause_iff, RecGroupDescriptorsOk]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.1 i.2⟩

theorem checkContDef_iff {types : Array BSubType} {s : BSubType} :
    checkContDef types s = true ↔ ContDefOk types s := by
  rcases s with ⟨typ, sup, fin, desc, descs⟩
  unfold checkContDef ContDefOk
  cases typ with
  | cont y =>
    simp only [CompType.cont.injEq, forall_eq']
    cases hd : types[y]? with
    | none => simp
    | some d =>
      rcases d with ⟨dt, _, _, _, _⟩
      cases dt <;> simp
  | func | struct | array => simp

theorem checkClauseSub_iff {hsub : Nat → Nat → Bool} {a b : Option Nat} :
    checkClauseSub hsub a b = true ↔ ClauseSub hsub a b := by
  cases a <;> cases b <;> simp [checkClauseSub, ClauseSub]

theorem checkSuperExt_iff {types : Array BSubType} {hsub : Nat → Nat → Bool} {s : BSubType} :
    checkSuperExt types hsub s = true ↔ SuperExtOk types hsub s := by
  unfold checkSuperExt SuperExtOk
  cases hs : s.supertype with
  | none => simp
  | some j =>
    simp only [Option.some.injEq, forall_eq']
    cases ht : types[j]? with
    | none => simp
    | some t =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', checkClauseSub_iff, Option.some.injEq,
        exists_eq_left']
      constructor
      · rintro ⟨⟨⟨hf, hc⟩, hd⟩, hb⟩
        refine ⟨hf, ?_, hd, hb⟩
        revert hc; split <;> simp_all
      · rintro ⟨hf, hc, hd, hb⟩
        refine ⟨⟨⟨hf, ?_⟩, hd⟩, hb⟩
        revert hc; split <;> simp_all

theorem checkHeapType_iff {types : Array BSubType} {h : HeapType Nat} :
    checkHeapType types h = true ↔ HeapTypeOk types h := by
  cases h <;> simp [checkHeapType, HeapTypeOk]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
