module

public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs

/-! # The plain renderer's conditional guard through checked expansion

The target preorder walk treats sugar as a leaf. Its expansion cannot expose an
annotation because the shape checker only admits constants and array construction.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Preservation

open Silmaril.Wasm.Wax.Full Target Target.Text SugarExpand

private def annotation : TInstr → Bool
  | .ifAnnotation .. => true
  | _ => false

private theorem walk_append (a b : List TInstr) :
    preorderList (a ++ b) = preorderList a ++ preorderList b := by
  induction a with
  | nil => rfl
  | cons i a ih => simp only [List.cons_append, preorderList, ih, List.append_assoc]

private theorem decimals (b : List TInstr) (h : (b.map decimalConst?).all Option.isSome = true) :
    (preorderList (instrs b)).any annotation = false := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h.1
    unfold decimalConst? at hn
    split at hn
    · exact ih h.2
    · contradiction

-- A checked character is one decimal constant. A checked string is a run
-- of decimal constants followed by array.new_fixed, including the empty run.
private theorem shape (f : Sugar TIdx) (e : List TInstr) (h : wellFormed f e = true) :
    (preorderList (instrs e)).any annotation = false := by
  cases f with
  | char c =>
    unfold wellFormed at h
    split at h
    · apply decimals
      simp only [List.map_cons, List.map_nil, List.all_cons, beq_iff_eq.mp h]
      rfl
    · contradiction
    · contradiction
  | string ty parts =>
    rw [wellFormed] at h
    split at h
    · rename_i t k r hr
      simp only [Bool.and_eq_true] at h
      have hd := decimals r.reverse h.1.1.1
      have he := congrArg List.reverse hr
      rw [List.reverse_reverse, List.reverse_cons] at he
      rw [he]
      clear h hr he
      generalize r.reverse = b at *
      induction b with
      | nil => rfl
      | cons i b ih =>
        simp only [List.cons_append, instrs, walk_append, List.any_append, Bool.or_eq_false_iff] at hd ⊢
        exact ⟨hd.1, ih hd.2⟩
    · contradiction

private theorem checks {a b : Except String Unit} (h : (do a; b) = .ok ()) :
    a = .ok () ∧ b = .ok () := by
  cases a with
  | error => contradiction
  | ok => exact ⟨rfl, h⟩

private theorem inner {k : Target.Hints TIdx} {i : TInstr}
    (h : checkInstr (.hinted k i) = .ok ()) : checkInstr i = .ok () := by
  by_cases hs : ∃ w t ps e, i = .sugar w (.string t ps) e
  · obtain ⟨_, _, _, _, rfl⟩ := hs
    contradiction
  · rw [checkInstr.eq_3 _ _ (fun w t ps e he => hs ⟨w, t, ps, e, he⟩)] at h
    exact h

private def checkOpt : Option (List TInstr) → Except String Unit
  | none => .ok ()
  | some b => checkInstrs b

set_option maxHeartbeats 1500000 in
private theorem guard (b : List TInstr) :
    checkInstrs b = .ok () →
    (preorderList (instrs b)).any annotation = (preorderList b).any annotation := by
  induction b using instrs.induct
    (motive_1 := fun i => checkInstr i = .ok () →
      (preorderList (instr i)).any annotation = i.preorder.any annotation)
    (motive_2 := fun o => checkOpt o = .ok () →
      (preorderOpt (opt o)).any annotation = (preorderOpt o).any annotation)
    (motive_4 := fun cs => checkCatches cs = .ok () →
      (preorderCatches (catches cs)).any annotation = (preorderCatches cs).any annotation) with
  | case1 w f e _ =>
    rename_i h
    rw [checkInstr] at h
    split at h
    · rw [instr, shape f e (by assumption)]; rfl
    · contradiction
  | case2 k i j hj ih =>
    rename_i h
    specialize ih (inner h)
    rw [hj, preorderList, preorderList, List.append_nil] at ih
    rw [instr, hj]
    change (preorderList [.hinted k j]).any annotation = _
    rw [preorderList, preorderList, List.append_nil]
    exact ih
  | case3 k i hn ih =>
    rename_i h
    rw [instr]
    split
    · rename_i j hj; exact (hn j hj).elim
    · exact ih (inner h)
  | case4 _ _ _ ih | case5 _ _ _ ih | case7 _ _ _ _ ih =>
    rename_i h
    rw [checkInstr] at h
    simp only [instr, preorderList, List.append_nil, Target.Instr.preorder, List.any_cons, ih h]
    rfl
  | case6 _ _ _ _ ht he =>
    rename_i h
    rw [checkInstr] at h
    obtain ⟨ht', he'⟩ := checks h
    simp only [instr, preorderList, List.append_nil, Target.Instr.preorder, List.any_cons,
      List.any_append, ht ht', he he']
    rfl
  | case8 _ _ b cs ca hb hc ha =>
    rename_i h
    have hx : (do checkInstrs b; checkCatches cs; checkOpt ca) = .ok () := by
      cases ca <;> rw [checkInstr] at h <;> exact h
    obtain ⟨hb', hr⟩ := checks hx
    obtain ⟨hc', ha'⟩ := checks hr
    simp only [instr, preorderList, List.append_nil, Target.Instr.preorder, List.any_cons,
      List.any_append, hb hb', hc hc', ha ha']
    rfl
  | case9 => rfl
  | case10 i a b c d e f g h =>
    rw [instr.eq_9 i a b c d e f g h, preorderList, preorderList, List.append_nil]
  | case11 => intro; rfl
  | case13 | case15 => rfl
  | case12 _ _ hi hb =>
    intro h
    rw [checkInstrs] at h
    obtain ⟨hi', hb'⟩ := checks h
    rw [instrs, walk_append, preorderList, List.any_append, List.any_append, hi hi', hb hb']
  | case14 _ _ _ hb hc =>
    rename_i h
    rw [checkCatches] at h
    obtain ⟨hb', hc'⟩ := checks h
    rw [catches, preorderCatches, preorderCatches, List.any_append, List.any_append, hb hb', hc hc']
  | case16 _ hb h => exact hb h

private def hasAnnotation (b : List TInstr) := (preorderList b).any annotation

private theorem guardMap (es : List (List TInstr)) (h : es.forM checkInstrs = .ok ()) :
    (es.map instrs).any hasAnnotation = es.any hasAnnotation := by
  induction es with
  | nil => rfl
  | cons b bs ih =>
    change (do checkInstrs b; bs.forM checkInstrs) = .ok () at h
    obtain ⟨hc, hs⟩ := checks h
    rw [List.map_cons, List.any_cons, List.any_cons, ih hs]
    exact congrArg (· || bs.any hasAnnotation) (guard b hc)

private theorem guardField (f : ModuleField) (h : check.checkField f = .ok ()) :
    Wat.hasIfAnnotation (field f) = Wat.hasIfAnnotation f := by
  cases f with
  | func _ _ _ b _ _ | global _ _ b _ => exact guard b h
  | table _ _ init _ =>
    cases init with
    | default => rfl
    | expr e => exact guard e h
    | segment es => exact guardMap es h
  | elem _ _ es m =>
    cases m with
    | active _ off =>
      rw [check.checkField] at h
      obtain ⟨hs, hm⟩ := checks h
      exact congrArg₂ (· || ·) (guardMap es hs) (guard off hm)
    | passive | declare =>
      rw [check.checkField] at h <;> try simp
      exact congrArg (· || false) (guardMap es (checks h).1)
  | data _ _ m =>
    cases m with
    | active _ off => exact guard off h
    | passive => rfl
  | moduleIf _ _ el => cases el <;> rfl
  | _ => rfl

public theorem guard_expand {m : Text.Module} (h : check m = .ok ()) :
    (expand m).fields.any Wat.hasIfAnnotation = m.fields.any Wat.hasIfAnnotation := by
  change (m.fields.map field).any _ = _
  unfold check at h
  generalize m.fields = fs at *
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [check.checkFields] at h
    obtain ⟨hf, hs⟩ := checks h
    rw [List.map_cons, List.any_cons, List.any_cons, guardField f hf, ih hs]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Preservation
