module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteConv.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Instr.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Decl
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.DeclBot
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Complete
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteTail
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteDead
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompletePoly
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteBrNull
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.SubLaws
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Link
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms

public section

/-! # Completeness for the judgement with bottom types, on `fragVL`

`stepRel_externConvertAny` and `stepRel_anyConvertExtern`: the conversions preserve the
state relation, for their `InstrT` rules and their bottom rules, in contexts satisfying
`Ctx.NullLaws`. With `CompletePoly`'s closure under that invariant (`checkBody_completeCP`)
this gives body and module completeness on `fragVL`. There is no fuel. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

section Steps

variable {C : Ctx} (L : C.SubLaws) (R : C.RefUp) (N : C.NullLaws)

include N in
omit L R in
/-- The converted reference keeps the nullability: from a matching operand, the result
matches. -/
theorem matches_conv {h : HeapType Nat} (hw : C.sub (.ref ⟨false, h⟩) (.ref ⟨true, h⟩) = true)
    {r₀ r : RefType Nat} (hm : C.Matches (.ref r₀) (.ref r)) :
    C.Matches (.ref ⟨r₀.nullable, h⟩) (.ref ⟨r.nullable, h⟩) := by
  cases h₀ : r₀.nullable <;> cases h₁ : r.nullable
  · exact .inl rfl
  · exact .inr hw
  · exfalso
    rcases hm with hm | hm
    · cases hm; simp_all
    · simp [N.mono _ _ hm h₀] at h₁
  · exact .inl rfl

omit L R N in
theorem matches_conv_none {h : HeapType Nat}
    (hw : C.sub (.ref ⟨false, h⟩) (.ref ⟨true, h⟩) = true) (r : RefType Nat) :
    C.Matches (.ref ⟨false, h⟩) (.ref ⟨r.nullable, h⟩) := by
  cases r.nullable
  · exact .inl rfl
  · exact .inr hw

include L R N in
theorem stepRel_externConvertAny : StepRel C .externConvertAny := by
  intro ι ι' a b h pre s hr
  generalize hI : (Instr.externConvertAny : BInstr) = I at h
  cases h with
  | lift hT hm _ =>
    subst hI
    cases hT with
    | ext h => exact absurd (inScope_iff.mpr (hasType_inScope h)) (by simp [inScope])
    | plain hs => simp [plainScope] at hs
    | externConvertAny r hsub =>
      obtain ⟨o, rfl, ho⟩ := omatchesL_single_inv hm
      obtain ⟨rr, s₁, hp, hr₁, hrr⟩ := popRef_rel L R (a := pre) hr ho
      rcases hrr with rfl | ⟨r₀, rfl, hr₀⟩
      · refine ⟨s₁.push [.ref ⟨false, .extern⟩], ?_, ?_⟩
        · simp [checkInstr, checkFlat, hp, bind, Except.bind, pure, Except.pure]
        · rw [push_single]
          simpa using pushOpd_rel (o₀ := .val (.ref ⟨false, .extern⟩))
            (o := .val (.ref ⟨r.nullable, .extern⟩)) hr₁ (matches_conv_none N.widenExtern r)
      · have hs : C.sub (.ref r₀) (.ref ⟨true, .any⟩) = true :=
          matches_sub L.refl (matches_trans L hr₀ (.inr hsub))
        refine ⟨s₁.push [.ref ⟨r₀.nullable, .extern⟩], ?_, ?_⟩
        · simp [checkInstr, checkFlat, hp, hs, bind, Except.bind, pure, Except.pure]
        · rw [push_single]
          simpa using pushOpd_rel (o₀ := .val (.ref ⟨r₀.nullable, .extern⟩))
            (o := .val (.ref ⟨r.nullable, .extern⟩)) hr₁ (matches_conv N N.widenExtern hr₀)
  | poly _ hp => simp [← hI, stackPoly] at hp
  | externConvertAnyBot o ho =>
    cases hI
    obtain ⟨x, s₁, hp, hx, hr₁⟩ := pop_rel hr
    refine ⟨s₁.push [.ref ⟨false, .extern⟩], ?_, push_rel hr₁ _⟩
    simp [checkInstr, checkFlat, popRef_botLike hp (ole_botLike hx ho), bind, Except.bind, pure,
      Except.pure]
  | _ => cases hI

include L R N in
theorem stepRel_anyConvertExtern : StepRel C .anyConvertExtern := by
  intro ι ι' a b h pre s hr
  generalize hI : (Instr.anyConvertExtern : BInstr) = I at h
  cases h with
  | lift hT hm _ =>
    subst hI
    cases hT with
    | ext h => exact absurd (inScope_iff.mpr (hasType_inScope h)) (by simp [inScope])
    | plain hs => simp [plainScope] at hs
    | anyConvertExtern r hsub =>
      obtain ⟨o, rfl, ho⟩ := omatchesL_single_inv hm
      obtain ⟨rr, s₁, hp, hr₁, hrr⟩ := popRef_rel L R (a := pre) hr ho
      rcases hrr with rfl | ⟨r₀, rfl, hr₀⟩
      · refine ⟨s₁.push [.ref ⟨false, .any⟩], ?_, ?_⟩
        · simp [checkInstr, checkFlat, hp, bind, Except.bind, pure, Except.pure]
        · rw [push_single]
          simpa using pushOpd_rel (o₀ := .val (.ref ⟨false, .any⟩))
            (o := .val (.ref ⟨r.nullable, .any⟩)) hr₁ (matches_conv_none N.widenAny r)
      · have hs : C.sub (.ref r₀) (.ref ⟨true, .extern⟩) = true :=
          matches_sub L.refl (matches_trans L hr₀ (.inr hsub))
        refine ⟨s₁.push [.ref ⟨r₀.nullable, .any⟩], ?_, ?_⟩
        · simp [checkInstr, checkFlat, hp, hs, bind, Except.bind, pure, Except.pure]
        · rw [push_single]
          simpa using pushOpd_rel (o₀ := .val (.ref ⟨r₀.nullable, .any⟩))
            (o := .val (.ref ⟨r.nullable, .any⟩)) hr₁ (matches_conv N N.widenAny hr₀)
  | poly _ hp => simp [← hI, stackPoly] at hp
  | anyConvertExternBot o ho =>
    cases hI
    obtain ⟨x, s₁, hp, hx, hr₁⟩ := pop_rel hr
    refine ⟨s₁.push [.ref ⟨false, .any⟩], ?_, push_rel hr₁ _⟩
    simp [checkInstr, checkFlat, popRef_botLike hp (ole_botLike hx ho), bind, Except.bind, pure,
      Except.pure]
  | _ => cases hI

end Steps

theorem labelClosed_nullLaws : LabelClosed Ctx.NullLaws :=
  fun _ _ N => ⟨N.mono, N.widenExtern, N.widenAny⟩

theorem flatOk_convFlat : FlatOkOn Ctx.NullLaws convFlat := by
  intro C L R N i hn hp
  simp only [convFlat, Bool.or_eq_true] at hp
  rcases hp with h | h
  · exact flatOk_brNullFlat L R hn h
  · cases i <;> simp at h
    · exact stepRel_externConvertAny L R N
    · exact stepRel_anyConvertExtern L R N

theorem moduleCtx_nullLaws (m : Module) (cd : Bool) : (moduleCtx m cd).NullLaws where
  mono r s h hr := by
    simp only [moduleCtx, TypeEnv.closure, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · cases h; exact hr
    · simp only [TypeEnv.valSub, TypeEnv.refSub, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at h
      rcases h.1 with h' | h'
      · simp_all
      · exact h'
  widenExtern := by simp [moduleCtx, TypeEnv.closure, TypeEnv.valSub, TypeEnv.refSub,
    TypeEnv.heapSub, absSub]
  widenAny := by simp [moduleCtx, TypeEnv.closure, TypeEnv.valSub, TypeEnv.refSub,
    TypeEnv.heapSub, absSub]

theorem fragVL_of_fragBL {l : List BInstr} (h : fragBL l = true) : fragVL l = true :=
  fragCL_mono (fun i _ h => by simp [convFlat, h]) l h

theorem fragF3L_of_fragVL {l : List BInstr} (h : fragVL l = true) : fragF3L l = true :=
  fragF3L_of_fragCL (fun i hn h => by
    cases i <;> simp_all [nested, convFlat, brNullFlat, polyFlat, stackPoly, fragF3,
      fragF3Flat, fragF1, fragF0, inScope, plainScope]) l h

/-! ## Bodies and modules -/

theorem checkBody_completeVL {C : Ctx} (L : C.SubLaws) (R : C.RefUp) (N : C.NullLaws)
    {n : Nat} {body : List BInstr} (hf : fragVL body = true) (h : BodyB C n body) :
    checkBody C n body = .ok () :=
  checkBody_completeCP labelClosed_nullLaws flatOk_convFlat L R N hf h

theorem nullLaws_body {C : Ctx} (N : C.NullLaws) (ls : Array BValType) (rs : List BValType) :
    ({ C with locals := ls, returns := rs } : Ctx).NullLaws := ⟨N.mono, N.widenExtern, N.widenAny⟩

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragVL`. -/
theorem checkModule_ok_iff_bodyVL {m : Module} {cd : Bool}
    (hF : ∀ c ∈ m.code, fragVL c.body = true) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p := by
  constructor
  · intro h
    obtain ⟨hp, hcov⟩ := checkModule_ok_iff.mp h
    obtain ⟨u, ht, h'⟩ := bind_ok hcov
    obtain ⟨v, hd, hc⟩ := bind_ok h'
    refine ⟨hp, by cases u; exact ht, by cases v; exact hd, fun p hp' => ?_⟩
    have hcode := checkCodes_mem hc p hp'
    obtain ⟨ps, rs, hft, hb⟩ := checkCode_body hcode
    exact ⟨ps, rs, hft, checkCode_locals hcode,
      checkBody_sound (fragF3L_of_fragVL (hF p.1 (mem_of_zipIdx hp'))) hb⟩
  · rintro ⟨hp, ht, hd, hb⟩
    have L := moduleCtx_subLaws (cd := cd) (checkTypes_wf ht)
    have R := moduleCtx_refUp m cd
    have N := moduleCtx_nullLaws m cd
    have hc : checkCodes m (moduleCtx m cd) m.code.zipIdx = .ok () :=
      checkCodes_of_mem fun p hp' => by
        obtain ⟨ps, rs, hft, hl, hB⟩ := hb p hp'
        exact checkCode_of_body hft hl
          (checkBody_completeVL (subLaws_body L _ _) (refUp_body R _ _) (nullLaws_body N _ _)
            (hF p.1 (mem_of_zipIdx hp')) hB)
    rw [checkModule_ok_iff]
    refine ⟨hp, ?_⟩
    simp only [checkCovered, ht, hd, hc, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
