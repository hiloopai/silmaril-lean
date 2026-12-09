module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDesc.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Link.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.DeclBot
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompletePoly
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteBrNull
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteConv
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteCast
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteDesc
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Link

public section

/-! # Completeness on the whole soundness fragment `fragF3`

`fragC` descends into legacy `try` (`CompletePoly`), so `fragF3 ⊆ fragGL`
(`fragGL_of_fragF3L`), and with `fragF3L_of_fragGL` the two fragments are equal. Body
completeness on `fragGL` is therefore completeness on `fragF3`, and with `Link`'s
soundness, the checker's body verdict is exactly `BodyB` there. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem descFlat_of_fragF3 {i : BInstr} (hn : nested i = false) (h : fragF3 i = true) :
    descFlat i = true := by
  cases i <;> simp_all [nested, fragF3, fragF3Flat, descFlat, castFlat, convFlat, brNullFlat,
    polyFlat, stackPoly]

mutual

theorem fragG_of_fragF3 (i : BInstr) (h : fragF3 i = true) : fragC descFlat i = true := by
  generalize hI : i = I at h ⊢
  cases hn : nested I
  · rw [fragC_flat hn]; exact descFlat_of_fragF3 hn h
  cases I <;> simp only [nested, Bool.false_eq_true] at hn
  case block _ _ b => simp only [fragC, fragF3] at h ⊢; exact fragGL_of_fragF3L b h
  case loop _ _ b => simp only [fragC, fragF3] at h ⊢; exact fragGL_of_fragF3L b h
  case «if» _ _ t e =>
    simp only [fragC, fragF3, Bool.and_eq_true] at h ⊢
    exact ⟨fragGL_of_fragF3L t h.1, fragGL_of_fragF3L e h.2⟩
  case tryTable _ _ _ b => simp only [fragC, fragF3] at h ⊢; exact fragGL_of_fragF3L b h
  case «try» _ _ b cs ca =>
    simp only [fragC, fragF3, Bool.and_eq_true] at h ⊢
    refine ⟨⟨fragGL_of_fragF3L b h.1.1, fragGC_of_fragF3C cs h.1.2⟩, ?_⟩
    cases ca with
    | none => rfl
    | some c => simp only [fragCO, fragF3O] at h ⊢; exact fragGL_of_fragF3L c h.2
termination_by 2 * sizeOf i + 1
decreasing_by
  all_goals first
    | (simp_wf; subst hI; simp; omega)
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

/-- **`fragF3 ⊆ fragGL`.** -/
theorem fragGL_of_fragF3L (l : List BInstr) (h : fragF3L l = true) : fragGL l = true := by
  generalize hI : l = I at h ⊢
  cases I with
  | nil => rfl
  | cons i is =>
    simp only [fragCL, fragF3L, Bool.and_eq_true] at h ⊢
    exact ⟨fragG_of_fragF3 i h.1, fragGL_of_fragF3L is h.2⟩
termination_by 2 * sizeOf l + 1
decreasing_by
  all_goals first
    | (simp_wf; subst hI; simp; omega)
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

theorem fragGC_of_fragF3C (cs : List (Spelling.binary.Idx × List BInstr))
    (h : fragF3C cs = true) : fragCC descFlat cs = true := by
  generalize hI : cs = I at h ⊢
  cases I with
  | nil => rfl
  | cons c cs' =>
    obtain ⟨t, b⟩ := c
    simp only [fragCC, fragF3C, Bool.and_eq_true] at h ⊢
    exact ⟨fragGL_of_fragF3L b h.1, fragGC_of_fragF3C cs' h.2⟩
termination_by 2 * sizeOf (Instr.try (R := Spelling.binary) () none [] cs none)
decreasing_by
  all_goals first
    | (simp_wf; subst hI; simp; omega)
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

end

theorem fragGL_iff_fragF3L (l : List BInstr) : fragGL l = true ↔ fragF3L l = true :=
  ⟨fragF3L_of_fragGL, fragGL_of_fragF3L l⟩

/-- **Body completeness on `fragF3`.** -/
theorem checkBody_completeF3 {C : Ctx} (L : C.SubLaws) (R : C.RefUp) (N : C.NullLaws)
    (D : C.DescLaws) {n : Nat} {body : List BInstr} (hf : fragF3L body = true)
    (h : BodyB C n body) : checkBody C n body = .ok () :=
  checkBody_completeGL L R N D (fragGL_of_fragF3L body hf) h

/-- **The body verdict is `BodyB`** on `fragF3`, in lawful contexts. -/
theorem checkBody_ok_iff_bodyB {C : Ctx} (L : C.SubLaws) (R : C.RefUp) (N : C.NullLaws)
    (D : C.DescLaws) {n : Nat} {body : List BInstr} (hf : fragF3L body = true) :
    checkBody C n body = .ok () ↔ BodyB C n body :=
  ⟨checkBody_sound hf, checkBody_completeF3 L R N D hf⟩

/-- **The module verdict, characterized by `BodyB`**, for every module whose bodies are
hint-free. -/
theorem checkModule_ok_iff_bodyB_noHint {m : Module} {cd : Bool}
    (hh : ∀ c ∈ m.code, ∀ j ∈ preorderList c.body, isHintedNode j = false) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p :=
  checkModule_ok_iff_bodyGL fun c hc => fragGL_of_fragF3L _ (fragF3L_of_noHint _ (hh c hc))

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
