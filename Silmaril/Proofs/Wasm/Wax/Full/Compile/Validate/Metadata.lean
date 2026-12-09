module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Metadata.Defs

public section

/-! # Metadata: attaching accepted hints loses none -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem hintsIn_add (hs : List (Nat × Hints Nat)) (n a b : Nat) :
    hintsIn hs n (a + b) = hintsIn hs n a ++ hintsIn hs (n + a) b := by
  simp only [hintsIn]
  rw [← List.range'_append_1, List.filterMap_append]

theorem hintsIn_one (hs : List (Nat × Hints Nat)) (n : Nat) :
    hintsIn hs n 1 = ((hintAt hs n).map (n, ·)).toList := by
  cases h : hintAt hs n <;> simp [hintsIn, h]

theorem hintsIn_succ (hs : List (Nat × Hints Nat)) (n L : Nat) :
    hintsIn hs n (L + 1) = ((hintAt hs n).map (n, ·)).toList ++ hintsIn hs (n + 1) L := by
  rw [Nat.add_comm, hintsIn_add, hintsIn_one]

mutual

theorem attach_instr (hs : List (Nat × Hints Nat)) (i : BInstr) (n : Nat)
    (hf : ∀ j ∈ i.preorder, isHinted j = false) :
    (attachInstr hs i n).2 = n + i.preorder.length ∧
    detachInstr (attachInstr hs i n).1 n = (i, n + i.preorder.length,
      hintsIn hs n i.preorder.length) := by
  cases i
  case block l t b =>
    obtain ⟨h₁, h₂⟩ := attach_list hs b (n + 1) (fun j hj => hf j (by simp [Instr.preorder, hj]))
    rcases e : attachList hs b (n + 1) with ⟨b', k⟩
    rw [e] at h₁ h₂; simp only at h₁ h₂; subst h₁
    simp only [attachInstr, e, Instr.preorder, List.length_cons, hintsIn_succ]
    refine ⟨by omega, ?_⟩
    cases hh : hintAt hs n <;> simp [detachInstr, h₂] <;> omega
  case loop l t b =>
    obtain ⟨h₁, h₂⟩ := attach_list hs b (n + 1) (fun j hj => hf j (by simp [Instr.preorder, hj]))
    rcases e : attachList hs b (n + 1) with ⟨b', k⟩
    rw [e] at h₁ h₂; simp only at h₁ h₂; subst h₁
    simp only [attachInstr, e, Instr.preorder, List.length_cons, hintsIn_succ]
    refine ⟨by omega, ?_⟩
    cases hh : hintAt hs n <;> simp [detachInstr, h₂] <;> omega
  case tryTable l t cs b =>
    obtain ⟨h₁, h₂⟩ := attach_list hs b (n + 1) (fun j hj => hf j (by simp [Instr.preorder, hj]))
    rcases e : attachList hs b (n + 1) with ⟨b', k⟩
    rw [e] at h₁ h₂; simp only at h₁ h₂; subst h₁
    simp only [attachInstr, e, Instr.preorder, List.length_cons, hintsIn_succ]
    refine ⟨by omega, ?_⟩
    cases hh : hintAt hs n <;> simp [detachInstr, h₂] <;> omega
  case «if» l t a el =>
    obtain ⟨h₁, h₂⟩ := attach_list hs a (n + 1) (fun j hj => hf j (by simp [Instr.preorder, hj]))
    rcases e : attachList hs a (n + 1) with ⟨a', k⟩
    rw [e] at h₁ h₂; simp only at h₁ h₂; subst h₁
    obtain ⟨h₃, h₄⟩ := attach_list hs el (n + 1 + (preorderList a).length)
      (fun j hj => hf j (by simp [Instr.preorder, hj]))
    rcases e' : attachList hs el (n + 1 + (preorderList a).length) with ⟨el', k'⟩
    rw [e'] at h₃ h₄; simp only at h₃ h₄; subst h₃
    simp only [attachInstr, e, e', Instr.preorder, List.length_cons, List.length_append,
      hintsIn_succ]
    refine ⟨by omega, ?_⟩
    have hsplit := hintsIn_add hs (n + 1) (preorderList a).length (preorderList el).length
    cases hh : hintAt hs n <;> simp [detachInstr, h₂, h₄, hsplit] <;> omega
  case «try» l t b cs ca =>
    obtain ⟨h₁, h₂⟩ := attach_list hs b (n + 1) (fun j hj => hf j (by simp [Instr.preorder, hj]))
    rcases e : attachList hs b (n + 1) with ⟨b', k⟩
    rw [e] at h₁ h₂; simp only at h₁ h₂; subst h₁
    obtain ⟨h₃, h₄⟩ := attach_catches hs cs (n + 1 + (preorderList b).length)
      (fun j hj => hf j (by simp [Instr.preorder, hj]))
    rcases e' : attachCatches hs cs (n + 1 + (preorderList b).length) with ⟨cs', k'⟩
    rw [e'] at h₃ h₄; simp only at h₃ h₄; subst h₃
    obtain ⟨h₅, h₆⟩ := attach_opt hs ca
      (n + 1 + (preorderList b).length + (preorderCatches (R := Spelling.binary) cs).length)
      (fun j hj => hf j (by simp [Instr.preorder, hj]))
    rcases e'' : attachOpt hs ca
      (n + 1 + (preorderList b).length + (preorderCatches (R := Spelling.binary) cs).length) with ⟨ca', k''⟩
    rw [e''] at h₅ h₆; simp only at h₅ h₆; subst h₅
    simp only [attachInstr, e, e', e'', Instr.preorder, List.length_cons, List.length_append,
      hintsIn_succ]
    refine ⟨by omega, ?_⟩
    have s₁ := hintsIn_add hs (n + 1) ((preorderList b).length + (preorderCatches (R := Spelling.binary) cs).length)
      (preorderOpt ca).length
    have s₂ := hintsIn_add hs (n + 1) (preorderList b).length (preorderCatches (R := Spelling.binary) cs).length
    have s₃ : hintsIn hs (n + 1)
        ((preorderList b).length + (preorderCatches (R := Spelling.binary) cs).length +
          (preorderOpt ca).length) =
        hintsIn hs (n + 1) (preorderList b).length ++
          hintsIn hs (n + 1 + (preorderList b).length)
            (preorderCatches (R := Spelling.binary) cs).length ++
          hintsIn hs (n + 1 + (preorderList b).length +
            (preorderCatches (R := Spelling.binary) cs).length) (preorderOpt ca).length := by
      rw [s₁, s₂, Nat.add_assoc (n + 1)]
    cases hh : hintAt hs n <;> simp only [detachInstr, h₂, h₄, h₆, s₃] <;>
      simp only [Option.map_none, Option.map_some, Option.toList_none, Option.toList_some,
        List.nil_append, List.cons_append, Prod.mk.injEq, true_and, and_true] <;> omega
  case hinted h j => simp [Instr.preorder, isHinted] at hf
  all_goals
    cases hh : hintAt hs n <;>
      simp [attachInstr, detachInstr, Instr.preorder, hintsIn_one, hh]

theorem attach_list (hs : List (Nat × Hints Nat)) (is : List BInstr) (n : Nat)
    (hf : ∀ j ∈ preorderList is, isHinted j = false) :
    (attachList hs is n).2 = n + (preorderList is).length ∧
    detachList (attachList hs is n).1 n = (is, n + (preorderList is).length,
      hintsIn hs n (preorderList is).length) := by
  match is with
  | [] => simp [attachList, detachList, preorderList, hintsIn]
  | i :: is =>
    obtain ⟨h₁, h₂⟩ := attach_instr hs i n (fun j hj => hf j (by simp [preorderList, hj]))
    rcases e : attachInstr hs i n with ⟨i', k⟩
    rw [e] at h₁ h₂; simp only at h₁ h₂; subst h₁
    obtain ⟨h₃, h₄⟩ := attach_list hs is (n + i.preorder.length)
      (fun j hj => hf j (by simp [preorderList, hj]))
    rcases e' : attachList hs is (n + i.preorder.length) with ⟨is', k'⟩
    rw [e'] at h₃ h₄; simp only at h₃ h₄; subst h₃
    simp only [attachList, e, e', preorderList, List.length_append]
    refine ⟨by omega, ?_⟩
    simp [detachList, h₂, h₄, hintsIn_add, Nat.add_assoc]

theorem attach_catches (hs : List (Nat × Hints Nat)) (cs : List (Nat × List BInstr)) (n : Nat)
    (hf : ∀ j ∈ preorderCatches (R := Spelling.binary) cs, isHinted j = false) :
    (attachCatches hs cs n).2 = n + (preorderCatches (R := Spelling.binary) cs).length ∧
    detachCatches (attachCatches hs cs n).1 n = (cs, n + (preorderCatches (R := Spelling.binary) cs).length,
      hintsIn hs n (preorderCatches (R := Spelling.binary) cs).length) := by
  match cs with
  | [] => simp [attachCatches, detachCatches, preorderCatches, hintsIn]
  | (t, b) :: cs =>
    obtain ⟨h₁, h₂⟩ := attach_list hs b n (fun j hj => hf j (by simp [preorderCatches, hj]))
    rcases e : attachList hs b n with ⟨b', k⟩
    rw [e] at h₁ h₂; simp only at h₁ h₂; subst h₁
    obtain ⟨h₃, h₄⟩ := attach_catches hs cs (n + (preorderList b).length)
      (fun j hj => hf j (by simp [preorderCatches, hj]))
    rcases e' : attachCatches hs cs (n + (preorderList b).length) with ⟨cs', k'⟩
    rw [e'] at h₃ h₄; simp only at h₃ h₄; subst h₃
    simp only [attachCatches, e, e', preorderCatches, List.length_append]
    refine ⟨by omega, ?_⟩
    simp [detachCatches, h₂, h₄, hintsIn_add, Nat.add_assoc]

theorem attach_opt (hs : List (Nat × Hints Nat)) (o : Option (List BInstr)) (n : Nat)
    (hf : ∀ j ∈ preorderOpt o, isHinted j = false) :
    (attachOpt hs o n).2 = n + (preorderOpt o).length ∧
    detachOpt (attachOpt hs o n).1 n = (o, n + (preorderOpt o).length,
      hintsIn hs n (preorderOpt o).length) := by
  match o with
  | none => simp [attachOpt, detachOpt, preorderOpt, hintsIn]
  | some b =>
    obtain ⟨h₁, h₂⟩ := attach_list hs b n (fun j hj => hf j (by simp [preorderOpt, hj]))
    rcases e : attachList hs b n with ⟨b', k⟩
    rw [e] at h₁ h₂; simp only at h₁ h₂; subst h₁
    simp only [attachOpt, e, preorderOpt]
    exact ⟨by simp, by simp [detachOpt, h₂]⟩

end

/-! ## Accepted metadata is placed and recovered exactly -/

theorem eraseDups_of_nodup : ∀ {l : List Nat}, l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | a :: as, h => by
    rw [List.nodup_cons] at h
    rw [List.eraseDups_cons]
    have : (as.filter fun b => !b == a) = as :=
      List.filter_eq_self.mpr (fun b hb => by
        have : b ≠ a := fun e => h.1 (e ▸ hb)
        simp [this])
    rw [this, eraseDups_of_nodup h.2]
termination_by l => l.length

theorem hintAt_iff {hs : List (Nat × Hints Nat)} (hnd : (hs.map (·.1)).Nodup) {j : Nat}
    {h : Hints Nat} : hintAt hs j = some h ↔ (j, h) ∈ hs := by
  induction hs with
  | nil => simp [hintAt]
  | cons p hs ih =>
    obtain ⟨k, g⟩ := p
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [hintAt, List.find?_cons, List.mem_cons, Prod.mk.injEq] at ih ⊢
    by_cases hk : k = j
    · subst hk
      simp only [beq_self_eq_true, Option.map_some, Option.some.injEq, true_and]
      constructor
      · rintro rfl; exact .inl rfl
      · rintro (rfl | hm)
        · rfl
        · exact absurd ⟨_, hm, rfl⟩ hnd.1
    · have : (k == j) = false := by simp [hk]
      have hjk : ¬ j = k := fun e => hk e.symm
      simp only [this, hjk, false_and, false_or]
      exact ih hnd.2

theorem mem_hintsIn {hs : List (Nat × Hints Nat)} {n k : Nat} {p : Nat × Hints Nat} :
    p ∈ hintsIn hs n k ↔ n ≤ p.1 ∧ p.1 < n + k ∧ hintAt hs p.1 = some p.2 := by
  obtain ⟨j, h⟩ := p
  simp only [hintsIn, List.mem_filterMap, List.mem_range'_1, Option.map_eq_some_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨h₁, h₂⟩, b, hb, rfl, rfl⟩; exact ⟨h₁, h₂, hb⟩
  · rintro ⟨h₁, h₂, hb⟩; exact ⟨j, ⟨h₁, h₂⟩, h, hb, rfl, rfl⟩

theorem checkHintsAt_lt {nFuncs : Nat} {instrs : List BInstr} :
    ∀ {hs : List (Nat × Hints Nat)}, checkHintsAt nFuncs instrs hs = .ok () →
      ∀ p ∈ hs, p.1 < instrs.length
  | [], _, _, hp => by cases hp
  | (n, h) :: rest, hc, p, hp => by
    simp only [checkHintsAt] at hc
    split at hc
    · rename_i i hi
      simp only [bind, Except.bind] at hc
      split at hc
      · cases hc
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact (List.getElem?_eq_some_iff.mp hi).1
        · exact checkHintsAt_lt hc p hp
    · cases hc

/-- **Attaching accepted hints loses none.** For a hint-free body and hints with distinct,
in-range ordinals, `attachHints` succeeds. Detaching its result gives back the body and
exactly the same hints, keyed by the same ordinals. -/
theorem attachHints_lossless (hs : List (Nat × Hints Nat)) (body : List BInstr)
    (hfree : ∀ j ∈ preorderList body, isHinted j = false) (hnd : (hs.map (·.1)).Nodup)
    (hin : ∀ p ∈ hs, p.1 < (preorderList body).length) :
    ∃ b, attachHints hs body = .ok b ∧ (detachHints b).1 = body ∧
      ∀ p, p ∈ (detachHints b).2 ↔ p ∈ hs := by
  obtain ⟨h₁, h₂⟩ := attach_list hs body 0 hfree
  rcases e : attachList hs body 0 with ⟨b, k⟩
  rw [e] at h₁ h₂; simp only at h₁ h₂; subst h₁
  refine ⟨b, ?_, ?_, ?_⟩
  · simp only [attachHints, e]
    simp [eraseDups_of_nodup hnd]
    intro x h hx; exact hin (x, h) hx
  · simp [detachHints, h₂]
  · intro p
    simp only [detachHints, h₂, mem_hintsIn, Nat.zero_le, true_and, Nat.zero_add]
    constructor
    · rintro ⟨-, hp⟩; exact (hintAt_iff hnd).mp hp
    · intro hp; exact ⟨hin p hp, (hintAt_iff hnd).mpr hp⟩

theorem checkEntries_ok {m : Module} : ∀ {es : List (Nat × CodeMetadata)},
    checkEntries m es = .ok () → ∀ e ∈ es, ∃ c, m.code[e.1]? = some c ∧
      checkCodeMetadata m.funcTypes.length c.body e.2 = .ok ()
  | [], _, _, he => by cases he
  | (k, cm) :: rest, hc, e, he => by
    simp only [checkEntries] at hc
    split at hc
    · rename_i c hcode
      simp only [bind, Except.bind] at hc
      split at hc
      · cases hc
      · rename_i u hu
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨c, hcode, by cases u; exact hu⟩
        · exact checkEntries_ok hc e he
    · cases hc

/-- **Accepted metadata is lossless.** If `checkMetadata` accepts an output, then for every
metadata entry the function exists. Attaching the entry's hints to its body succeeds, and
detaching gives back the body and exactly those hints. -/
theorem checkMetadata_lossless {o : Output} (h : checkMetadata o = .ok ()) :
    ∀ e ∈ o.metadata.code, ∃ c, o.payload.code[e.1]? = some c ∧ ∃ b,
      attachHints e.2.hints c.body = .ok b ∧ (detachHints b).1 = c.body ∧
      ∀ p, p ∈ (detachHints b).2 ↔ p ∈ e.2.hints := by
  intro e he
  simp only [checkMetadata] at h
  split at h
  · cases h
  rename_i hfree
  split at h
  · cases h
  obtain ⟨c, hc, hcm⟩ := checkEntries_ok h e he
  refine ⟨c, hc, ?_⟩
  simp only [checkCodeMetadata] at hcm
  split at hcm
  · rename_i hnd
    apply attachHints_lossless _ _ _ hnd (checkHintsAt_lt hcm)
    intro j hj
    simp only [Bool.not_eq_true, Bool.not_eq_false', List.all_eq_true] at hfree
    have := hfree c (List.mem_of_getElem? hc) j hj
    simpa using this
  · cases hcm

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
