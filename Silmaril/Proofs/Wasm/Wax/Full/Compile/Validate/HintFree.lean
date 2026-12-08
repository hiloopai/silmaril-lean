module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Join.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Walk.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Normalize.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTail.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTry.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Metadata.Defs

public section

/-! # Detached bodies are hint-free

`detachHints` removes every `hinted` wrapper, so its body is hint-free and the module
equivalence of `CompleteTry` applies to it. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

mutual

theorem detachInstr_noHint (i : BInstr) (n : Nat) :
    ∀ j ∈ (detachInstr i n).1.preorder, isHintedNode j = false := by
  cases i
  case hinted hs j =>
    rcases h : detachInstr j n with ⟨j', k, hs'⟩
    have := detachInstr_noHint j n
    rw [h] at this
    simpa only [detachInstr, h] using this
  case block l t b =>
    rcases h : detachList b (n + 1) with ⟨b', k, hs⟩
    have := detachList_noHint b (n + 1)
    rw [h] at this
    intro x hx
    simp only [detachInstr, h, Instr.preorder, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact this x hx
  case loop l t b =>
    rcases h : detachList b (n + 1) with ⟨b', k, hs⟩
    have := detachList_noHint b (n + 1)
    rw [h] at this
    intro x hx
    simp only [detachInstr, h, Instr.preorder, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact this x hx
  case «if» l t a e =>
    rcases h₁ : detachList a (n + 1) with ⟨a', k, hs⟩
    rcases h₂ : detachList e k with ⟨e', k', hs'⟩
    have ha := detachList_noHint a (n + 1)
    have he := detachList_noHint e k
    rw [h₁] at ha; rw [h₂] at he
    intro x hx
    simp only [detachInstr, h₁, h₂, Instr.preorder, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · rfl
    · exact ha x hx
    · exact he x hx
  case tryTable l t cs b =>
    rcases h : detachList b (n + 1) with ⟨b', k, hs⟩
    have := detachList_noHint b (n + 1)
    rw [h] at this
    intro x hx
    simp only [detachInstr, h, Instr.preorder, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact this x hx
  case «try» l t b cs ca =>
    rcases h₁ : detachList b (n + 1) with ⟨b', k, hs⟩
    rcases h₂ : detachCatches cs k with ⟨cs', k', hs'⟩
    rcases h₃ : detachOpt ca k' with ⟨ca', k'', hs''⟩
    have hb := detachList_noHint b (n + 1)
    have hc := detachCatches_noHint cs k
    have ho := detachOpt_noHint ca k'
    rw [h₁] at hb; rw [h₂] at hc; rw [h₃] at ho
    intro x hx
    simp only [detachInstr, h₁, h₂, h₃, Instr.preorder, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | (hx | hx) | hx
    · rfl
    · exact hb x hx
    · exact hc x hx
    · exact ho x hx
  case ifAnnotation c _ _ => exact (c : Empty).elim
  case sugar w _ _ => exact (w : Empty).elim
  all_goals
    intro x hx
    simp only [detachInstr, Instr.preorder, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    rfl

theorem detachList_noHint (l : List BInstr) (n : Nat) :
    ∀ j ∈ preorderList (detachList l n).1, isHintedNode j = false := by
  match l with
  | [] => simp [detachList, preorderList]
  | i :: is =>
    rcases h₁ : detachInstr i n with ⟨i', k, hs⟩
    rcases h₂ : detachList is k with ⟨is', k', hs'⟩
    have hi := detachInstr_noHint i n
    have hl := detachList_noHint is k
    rw [h₁] at hi; rw [h₂] at hl
    intro x hx
    simp only [detachList, h₁, h₂, preorderList, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hi x hx
    · exact hl x hx

theorem detachCatches_noHint (cs : List (Nat × List BInstr)) (n : Nat) :
    ∀ j ∈ preorderCatches (detachCatches cs n).1, isHintedNode j = false := by
  match cs with
  | [] => simp [detachCatches, preorderCatches]
  | (t, b) :: cs =>
    rcases h₁ : detachList b n with ⟨b', k, hs⟩
    rcases h₂ : detachCatches cs k with ⟨cs', k', hs'⟩
    have hb := detachList_noHint b n
    have hc := detachCatches_noHint cs k
    rw [h₁] at hb; rw [h₂] at hc
    intro x hx
    simp only [detachCatches, h₁, h₂, preorderCatches, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hb x hx
    · exact hc x hx

theorem detachOpt_noHint (o : Option (List BInstr)) (n : Nat) :
    ∀ j ∈ preorderOpt (detachOpt o n).1, isHintedNode j = false := by
  match o with
  | none => simp [detachOpt, preorderOpt]
  | some b =>
    rcases h : detachList b n with ⟨b', k, hs⟩
    have hb := detachList_noHint b n
    rw [h] at hb
    simpa only [detachOpt, h, preorderOpt] using hb

end

/-- A detached body is hint-free. -/
theorem detachHints_noHint (b : List BInstr) :
    ∀ j ∈ preorderList (detachHints b).1, isHintedNode j = false := by
  have := detachList_noHint b 0
  rcases h : detachList b 0 with ⟨b', k, hs⟩
  rw [h] at this
  simpa only [detachHints, h] using this

/-- An erased body is hint-free. -/
theorem eraseHints_noHint (b : List BInstr) :
    ∀ j ∈ preorderList (eraseHints b), isHintedNode j = false :=
  detachHints_noHint b

/-- **The module verdict, characterized by `BodyB`**, when every body is a detached body. -/
theorem checkModule_ok_iff_bodyB_detached {m : Module} {cd : Bool}
    (hd : ∀ c ∈ m.code, ∃ b, c.body = (detachHints b).1) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p :=
  checkModule_ok_iff_bodyB_noHint fun c hc => by
    obtain ⟨b, hb⟩ := hd c hc
    rw [hb]; exact detachHints_noHint b

/-- **The verdict of the metadata-erased payload**, characterized by `BodyB`. -/
theorem checkModule_eraseMetadata_ok_iff (m : Module) (cd : Bool) :
    checkModule m.eraseMetadata cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.eraseMetadata.proposals) ∧
      checkTypes m.eraseMetadata.types = .ok () ∧
      checkDecls m.eraseMetadata (moduleCtx m.eraseMetadata cd) = .ok () ∧
      ∀ p ∈ m.eraseMetadata.code.zipIdx, CodeTypedB m.eraseMetadata cd p :=
  checkModule_ok_iff_bodyB_detached fun c hc => by
    simp only [Module.eraseMetadata, List.mem_map] at hc
    obtain ⟨c₀, -, rfl⟩ := hc
    exact ⟨c₀.body, rfl⟩

/-- An output whose metadata is accepted has hint-free payload bodies. -/
theorem payload_noHint_of_checkMetadata {o : Output} (h : checkMetadata o = .ok ()) :
    ∀ c ∈ o.payload.code, ∀ j ∈ preorderList c.body, isHintedNode j = false := by
  intro c hc j hj
  have hall : (o.payload.code.all fun c => (preorderList c.body).all (!isHinted ·)) = true := by
    cases hn : (o.payload.code.all fun c => (preorderList c.body).all (!isHinted ·))
    · simp [checkMetadata, hn] at h
    · rfl
  have := List.all_eq_true.mp (List.all_eq_true.mp hall c hc) j hj
  cases j <;> simp_all [isHinted, isHintedNode]

/-- **The validity verdict of a metadata-checked output, characterized by `BodyB`.** -/
theorem checkModule_ok_iff_bodyB_of_checkMetadata {o : Output} {cd : Bool}
    (hm : checkMetadata o = .ok ()) :
    checkModule o.payload cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ o.payload.proposals) ∧
      checkTypes o.payload.types = .ok () ∧
      checkDecls o.payload (moduleCtx o.payload cd) = .ok () ∧
      ∀ p ∈ o.payload.code.zipIdx, CodeTypedB o.payload cd p :=
  checkModule_ok_iff_bodyB_noHint (payload_noHint_of_checkMetadata hm)

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
