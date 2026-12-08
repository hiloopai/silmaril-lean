module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteCast.Defs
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
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteConv
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Link
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms

public section

/-! # Completeness for the judgement with bottom types, on `fragKL`

The annotated casts preserve the state relation: the checker pops the annotated operand
types (which the operands match) and pushes exactly the declared results. `brCast_rel`
covers the four branching casts; `stepRel_refCastDescEq` the descriptor cast. With
`CompletePoly`'s closure this gives body and module completeness on `fragKL`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

section Steps

variable {C : Ctx} (L : C.SubLaws) (R : C.RefUp)

include L R in
/-- `brCast` from a state whose top matches the label prefix and the cast source. -/
theorem brCast_rel {l : Nat} {r₁ r₂ : RefType Nat} {fail : Bool} {Ls : List BValType}
    {t : BValType} (hl : C.labels[l]? = some (Ls ++ [t])) (hc : C.castOk r₁ r₂ = true)
    (hr : C.sub (.ref (if fail then Ctx.diff r₁ r₂ else r₂)) t = true)
    {ι : Init} {pre x : List Opd} {o : Opd} {s : St} (h : Rel C s ι (pre ++ x ++ [o]))
    (hx : C.OMatchesL x Ls) (ho : C.OMatches o (.ref r₁)) :
    ∃ s', C.brCast l r₁ r₂ fail s = .ok s' ∧
      Rel C s' ι (pre ++ Ls.map .val ++ [.val (.ref (if fail then r₂ else Ctx.diff r₁ r₂))]) := by
  obtain ⟨r', rfl⟩ := R _ _ hr
  obtain ⟨s₁, h₁, hr₁⟩ := popT_rel L R h ho
  obtain ⟨s₂, h₂, hr₂⟩ := popTs_rel L R hr₁ hx
  refine ⟨(s₂.push Ls).push [.ref (if fail then r₂ else Ctx.diff r₁ r₂)], ?_,
    push_rel (push_rel hr₂ Ls) _⟩
  simp [Ctx.brCast, hc, labelLastRef_of hl, hr, h₁, h₂, bind, Except.bind, pure, Except.pure]

include L R in
theorem stepRel_brOnCast (l : Nat) (r₁ r₂ : RefType Nat) (fail : Bool) :
    StepRel C (if fail then .brOnCastFail l r₁ r₂ else .brOnCast l r₁ r₂) := by
  intro ι ι' a b h pre s hr
  generalize hI : (if fail then .brOnCastFail l r₁ r₂ else .brOnCast l r₁ r₂ : BInstr) = I at h
  cases h with
  | lift hT hm _ =>
    subst hI
    cases fail <;> simp only [Bool.false_eq_true, ↓reduceIte] at hT ⊢ <;> cases hT
    all_goals first
      | (exact absurd (inScope_iff.mpr (hasType_inScope ‹_›)) (by simp [inScope]))
      | (exfalso; simp_all [plainScope]; done)
      | skip
    all_goals
      obtain ⟨x, y, rfl, hx, hy⟩ := omatchesL_append_inv hm
      obtain ⟨o, rfl, ho⟩ := omatchesL_single_inv hy
      first
        | obtain ⟨s', hs, hr'⟩ := brCast_rel L R (fail := false) ‹C.labels[l]? = some _›
            ‹C.castOk r₁ r₂ = true› (by simpa using ‹C.sub (.ref _) _ = true›)
            (by simpa using hr) hx ho
          exact ⟨s', by simpa [checkInstr, checkFlat] using hs, by simpa using hr'⟩
        | obtain ⟨s', hs, hr'⟩ := brCast_rel L R (fail := true) ‹C.labels[l]? = some _›
            ‹C.castOk r₁ r₂ = true› (by simpa using ‹C.sub (.ref _) _ = true›)
            (by simpa using hr) hx ho
          exact ⟨s', by simpa [checkInstr, checkFlat] using hs, by simpa using hr'⟩
  | poly _ hp => subst hI; cases fail <;> simp [stackPoly] at hp
  | _ => cases fail <;> simp at hI

include L R in
theorem stepRel_brOnCastDescEq (l : Nat) (r₁ r₂ : RefType Nat) (fail : Bool) :
    StepRel C (if fail then .brOnCastDescEqFail l r₁ r₂ else .brOnCastDescEq l r₁ r₂) := by
  intro ι ι' a b h pre s hr
  generalize hI : (if fail then .brOnCastDescEqFail l r₁ r₂ else .brOnCastDescEq l r₁ r₂ :
    BInstr) = I at h
  cases h with
  | lift hT hm _ =>
    subst hI
    cases fail <;> simp only [Bool.false_eq_true, ↓reduceIte] at hT ⊢ <;> cases hT
    all_goals first
      | (exact absurd (inScope_iff.mpr (hasType_inScope ‹_›)) (by simp [inScope]))
      | (exfalso; simp_all [plainScope]; done)
      | skip
    all_goals
      rw [show ∀ (A : List BValType) (u v : BValType), A ++ [u, v] = (A ++ [u]) ++ [v] by simp]
        at hm
      obtain ⟨x', y, rfl, hx', hy⟩ := omatchesL_append_inv hm
      obtain ⟨o₂, rfl, ho₂⟩ := omatchesL_single_inv hy
      obtain ⟨x, y', rfl, hx, hy'⟩ := omatchesL_append_inv hx'
      obtain ⟨o, rfl, ho⟩ := omatchesL_single_inv hy'
      obtain ⟨s₁, h₁, hr₁⟩ := popT_rel L R (a := pre ++ x ++ [o]) (by simpa using hr) ho₂
      first
        | obtain ⟨s', hs, hr'⟩ := brCast_rel L R (fail := false) ‹C.labels[l]? = some _›
            ‹C.castOk r₁ r₂ = true› (by simpa using ‹C.sub (.ref _) _ = true›)
            hr₁ hx ho
          exact ⟨s', by simpa [checkInstr, checkFlat, ‹C.descOperand _ = .ok _›, h₁, bind,
            Except.bind] using hs, by simpa using hr'⟩
        | obtain ⟨s', hs, hr'⟩ := brCast_rel L R (fail := true) ‹C.labels[l]? = some _›
            ‹C.castOk r₁ r₂ = true› (by simpa using ‹C.sub (.ref _) _ = true›)
            hr₁ hx ho
          exact ⟨s', by simpa [checkInstr, checkFlat, ‹C.descOperand _ = .ok _›, h₁, bind,
            Except.bind] using hs, by simpa using hr'⟩
  | poly _ hp => subst hI; cases fail <;> simp [stackPoly] at hp
  | _ => cases fail <;> simp at hI

include L R in
theorem stepRel_refCastDescEq (r : RefType Nat) : StepRel C (.refCastDescEq r) := by
  intro ι ι' a b h pre s hr
  generalize hI : (Instr.refCastDescEq r : BInstr) = I at h
  cases h with
  | lift hT hm _ =>
    subst hI
    cases hT with
    | ext h => exact absurd (inScope_iff.mpr (hasType_inScope h)) (by simp [inScope])
    | plain hs => simp [plainScope] at hs
    | @refCastDescEq _ _ _ t d ht hd =>
      match a, hm with
      | [o₁, o₂], ⟨h₁, h₂, _⟩ =>
        obtain ⟨s₁, hp₁, hr₁⟩ := popT_rel L R (a := pre ++ [o₁]) (by simpa using hr) h₂
        obtain ⟨s₂, hp₂, hr₂⟩ := popT_rel L R hr₁ h₁
        exact ⟨s₂.push [.ref r], by simp [checkInstr, checkFlat, ht, hd, hp₁, hp₂, bind,
          Except.bind, pure, Except.pure], push_rel hr₂ _⟩
  | poly _ hp => simp [← hI, stackPoly] at hp
  | _ => cases hI

end Steps

theorem flatOk_castFlat : FlatOkOn Ctx.NullLaws castFlat := by
  intro C L R N i hn hp
  simp only [castFlat, Bool.or_eq_true] at hp
  rcases hp with h | h
  · exact flatOk_convFlat L R N hn h
  · cases i <;> simp at h <;> first
      | exact stepRel_brOnCast L R _ _ _ false
      | exact stepRel_brOnCast L R _ _ _ true
      | exact stepRel_refCastDescEq L R _
      | exact stepRel_brOnCastDescEq L R _ _ _ false
      | exact stepRel_brOnCastDescEq L R _ _ _ true

theorem fragKL_of_fragVL {l : List BInstr} (h : fragVL l = true) : fragKL l = true :=
  fragCL_mono (fun i _ h => by simp [castFlat, h]) l h

theorem fragF3L_of_fragKL {l : List BInstr} (h : fragKL l = true) : fragF3L l = true :=
  fragF3L_of_fragCL (fun i hn h => by
    cases i <;> simp_all [nested, castFlat, convFlat, brNullFlat, polyFlat, stackPoly, fragF3,
      fragF3Flat, fragF1, fragF0, inScope, plainScope]) l h

/-! ## Bodies and modules -/

theorem checkBody_completeKL {C : Ctx} (L : C.SubLaws) (R : C.RefUp) (N : C.NullLaws)
    {n : Nat} {body : List BInstr} (hf : fragKL body = true) (h : BodyB C n body) :
    checkBody C n body = .ok () :=
  checkBody_completeCP labelClosed_nullLaws flatOk_castFlat L R N hf h

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragKL`. -/
theorem checkModule_ok_iff_bodyKL {m : Module} {cd : Bool}
    (hF : ∀ c ∈ m.code, fragKL c.body = true) :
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
      checkBody_sound (fragF3L_of_fragKL (hF p.1 (mem_of_zipIdx hp'))) hb⟩
  · rintro ⟨hp, ht, hd, hb⟩
    have L := moduleCtx_subLaws (cd := cd) (checkTypes_wf ht)
    have R := moduleCtx_refUp m cd
    have N := moduleCtx_nullLaws m cd
    have hc : checkCodes m (moduleCtx m cd) m.code.zipIdx = .ok () :=
      checkCodes_of_mem fun p hp' => by
        obtain ⟨ps, rs, hft, hl, hB⟩ := hb p hp'
        exact checkCode_of_body hft hl
          (checkBody_completeKL (subLaws_body L _ _) (refUp_body R _ _) (nullLaws_body N _ _)
            (hF p.1 (mem_of_zipIdx hp')) hB)
    rw [checkModule_ok_iff]
    refine ⟨hp, ?_⟩
    simp only [checkCovered, ht, hd, hc, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
