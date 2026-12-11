module

public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs

/-! # Stability of the common expansion used by plain WAT and binary resolution -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Preservation

open Silmaril.Wasm.Wax.Full Target Target.Text SugarExpand

-- Along with the fixed point, record absence of a sugar
-- head to discharge the special check for a hint on a string.
private def Normal (i : TInstr) : Prop :=
  instr i = [i] ∧ checkInstr i = .ok () ∧ ∀ w f e, i ≠ .sugar w f e

private def Stable (b : List TInstr) : Prop := ∀ i ∈ b, Normal i

private theorem fixed {b : List TInstr} (h : Stable b) :
    instrs b = b ∧ checkInstrs b = .ok () := by
  induction b with
  | nil => exact ⟨rfl, rfl⟩
  | cons i b ih =>
    obtain ⟨hi, hc, _⟩ := h i (.head _)
    obtain ⟨hb, hbc⟩ := ih fun j hj => h j (.tail _ hj)
    rw [instrs, hi, hb, checkInstrs, hc, hbc]
    exact ⟨rfl, rfl⟩

private theorem singleton {i : TInstr} (h : Normal i) : Stable [i] := by
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  exact h

private def checkOpt : Option (List TInstr) → Except String Unit
  | none => .ok ()
  | some b => checkInstrs b

set_option maxHeartbeats 1500000 in
private theorem stable (b : List TInstr) : Stable (instrs b) := by
  induction b using instrs.induct
    (motive_1 := fun i => Stable (instr i))
    (motive_2 := fun o => opt (opt o) = opt o ∧ checkOpt (opt o) = .ok ())
    (motive_4 := fun cs => catches (catches cs) = catches cs ∧ checkCatches (catches cs) = .ok ()) with
  | case1 _ _ _ ih => rw [instr]; exact ih
  | case2 h i j he ih =>
    -- The hint survives precisely when the expansion has one instruction.
    rw [he] at ih
    obtain ⟨hj, hc, hn⟩ := ih j (.head _)
    rw [instr, he]
    apply singleton
    refine ⟨?_, ?_, by intro _ _ _ heq; cases heq⟩
    · rw [instr, hj]
    · rw [checkInstr.eq_3 _ _ (fun w t ps e => hn w (.string t ps) e), hc]
  | case3 h i hn ih =>
    -- Otherwise expansion returns the inner list without a hint.
    rw [instr]
    split
    · rename_i j hj; exact (hn j hj).elim
    · exact ih
  | case4 _ _ _ ih | case5 _ _ _ ih | case7 _ _ _ _ ih =>
    rw [instr]
    apply singleton
    exact ⟨by rw [instr, (fixed ih).1], by rw [checkInstr, (fixed ih).2], by intro _ _ _ heq; cases heq⟩
  | case6 _ _ _ _ ht he =>
    rw [instr]
    apply singleton
    exact ⟨by rw [instr, (fixed ht).1, (fixed he).1],
      by rw [checkInstr, (fixed ht).2, (fixed he).2]; rfl, by intro _ _ _ heq; cases heq⟩
  | case8 _ _ _ _ ca hb hc ha =>
    rw [instr]
    apply singleton
    refine ⟨by rw [instr, (fixed hb).1, hc.1, ha.1], ?_, by intro _ _ _ heq; cases heq⟩
    cases ca <;> simp only [opt, checkOpt] at ha ⊢ <;>
      simp only [checkInstr, (fixed hb).2, hc.2, ha.2] <;> rfl
  | case9 _ _ e ht he =>
    rw [instr]
    apply singleton
    refine ⟨by rw [instr, (fixed ht).1, he.1], ?_, by intro _ _ _ heq; cases heq⟩
    cases e <;> simp only [opt, checkOpt] at he ⊢ <;>
      simp only [checkInstr, (fixed ht).2, he.2] <;> rfl
  | case10 i a b c d e f g h =>
    have hi := instr.eq_9 i a b c d e f g h
    rw [hi]
    refine singleton ⟨hi, ?_, a⟩
    rw [checkInstr] <;> first | rfl | assumption | exact fun k _ _ _ _ => b k _
  | case11 => exact fun _ h => nomatch h
  | case12 _ _ hi hb =>
    rw [instrs]
    intro j hj
    exact (List.mem_append.mp hj).elim (hi j) (hb j)
  | case13 | case15 => exact ⟨rfl, rfl⟩
  | case14 _ _ _ hb hc =>
    rw [catches, catches, (fixed hb).1, hc.1, checkCatches, (fixed hb).2, hc.2]
    exact ⟨rfl, rfl⟩
  | case16 _ hb =>
    rw [opt, opt, (fixed hb).1, checkOpt, (fixed hb).2]
    exact ⟨rfl, rfl⟩

private theorem stableMap (es : List (List TInstr)) :
    (es.map instrs).map instrs = es.map instrs ∧
    (es.map instrs).forM checkInstrs = .ok () := by
  induction es with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    obtain ⟨hb, hc⟩ := fixed (stable b)
    simp only [List.map_cons, hb, ih.1]
    refine ⟨trivial, ?_⟩
    change (do checkInstrs (instrs b); (bs.map instrs).forM checkInstrs) = _
    rw [hc, ih.2]
    rfl

private theorem stableField (f : ModuleField) :
    field (field f) = field f ∧ check.checkField (field f) = .ok () := by
  induction f using field.induct
    (motive_1 := fun fs => field.fields (field.fields fs) = field.fields fs ∧
      check.checkFields (field.fields fs) = .ok ()) with
  | case1 _ _ _ b _ _ | case2 _ _ b _ | case3 _ _ b _ | case6 _ _ _ b =>
    rw [field, field, (fixed (stable b)).1, check.checkField, (fixed (stable b)).2]
    exact ⟨rfl, rfl⟩
  | case4 _ _ es _ =>
    rw [field, field, (stableMap es).1, check.checkField, (stableMap es).2]
    exact ⟨rfl, rfl⟩
  | case5 _ _ es mode =>
    cases mode <;> simp only [field, check.checkField, (stableMap es).1, (stableMap es).2,
      (fixed (stable _)).1, (fixed (stable _)).2] <;> exact ⟨trivial, rfl⟩
  | case7 _ _ el ht he =>
    cases el with
    | none =>
      rw [field, field, ht.1, check.checkField, ht.2]
      exact ⟨rfl, rfl⟩
    | some e =>
      change _ ∧ _ at he
      simp only [field, ht.1, he.1, check.checkField, ht.2, he.2]
      exact ⟨trivial, rfl⟩
  | case8 f a b c d e g h =>
    have hf := field.eq_10 f a b c d e g h
    rw [hf]
    exact ⟨hf, by rw [check.checkField] <;> first | rfl | assumption⟩
  | case9 => exact ⟨rfl, rfl⟩
  | case10 _ _ hf hs =>
    rw [field.fields, field.fields, hf.1, hs.1, check.checkFields, hf.2, hs.2]
    exact ⟨rfl, rfl⟩

private theorem stableFields (fs : List ModuleField) :
    (fs.map field).map field = fs.map field ∧ check.checkFields (fs.map field) = .ok () := by
  induction fs with
  | nil => exact ⟨rfl, rfl⟩
  | cons f fs ih =>
    simp only [List.map_cons, (stableField f).1, ih.1, check.checkFields, (stableField f).2, ih.2]
    exact ⟨trivial, rfl⟩

public theorem expandChecked_expand (m : Text.Module) :
    expandChecked (expand m) = .ok (expand m) := by
  obtain ⟨h, hc⟩ := stableFields m.fields
  simp only [expandChecked, check, expand, h, hc]
  rfl

public theorem resolve_expand (opts : Resolve.Options) {m : Text.Module} (h : check m = .ok ()) :
    Resolve.module_ opts (expand m) = Resolve.module_ opts m := by
  have he : expandChecked m = .ok (expand m) := by rw [expandChecked, h]; rfl
  unfold Resolve.module_
  rw [expandChecked_expand, he]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Preservation
