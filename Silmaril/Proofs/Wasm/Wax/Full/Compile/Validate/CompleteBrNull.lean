module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteBrNull.Defs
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
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Link
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms

public section

/-! # Completeness for the judgement with bottom types, on `fragBL`

`stepRel_brOnNull` and `stepRel_brOnNonNull`: the null branches preserve the state relation,
for their `InstrT` rules and their bottom rules. With `CompletePoly`'s closure this gives
body and module completeness on `fragBL`. There is no fuel. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

section Steps

variable {C : Ctx} (L : C.SubLaws) (R : C.RefUp)

include L in
theorem matches_nonNull {r₀ r : RefType Nat} (h : C.Matches (.ref r₀) (.ref r)) :
    C.Matches (.ref ⟨false, r₀.typ⟩) (.ref ⟨false, r.typ⟩) := by
  rcases h with h | h
  · cases h; exact .inl rfl
  · exact .inr (L.nonNull _ _ h)

theorem ole_botLike {x o : Opd} (h : OLe C x o) (ho : o = .bot ∨ o = .botRef) :
    x = .bot ∨ x = .botRef := by
  rcases ho with rfl | rfl
  · exact .inl (ole_bot h)
  · cases x with
    | bot => exact .inl rfl
    | botRef => exact .inr rfl
    | val u => exact h.elim

theorem popRef_botLike {s s₁ : St} {x : Opd} (hp : s.pop = .ok (x, s₁))
    (hx : x = .bot ∨ x = .botRef) : s.popRef = .ok (none, s₁) := by
  rcases hx with rfl | rfl <;> simp [St.popRef, hp, bind, Except.bind, pure, Except.pure]

include L R in
theorem stepRel_brOnNull (l : Nat) : StepRel C (.brOnNull l) := by
  intro ι ι' a b h pre s hr
  generalize hI : (Instr.brOnNull l : BInstr) = I at h
  cases h with
  | lift hT hm _ =>
    subst hI
    cases hT with
    | ext h => exact absurd (inScope_iff.mpr (hasType_inScope h)) (by simp [inScope])
    | plain hs => simp [plainScope] at hs
    | @brOnNull _ _ _ Ls hl r =>
      obtain ⟨x, y, rfl, hx, hy⟩ := omatchesL_append_inv hm
      obtain ⟨o, rfl, ho⟩ := omatchesL_single_inv hy
      obtain ⟨rr, s₁, hp, hr₁, hrr⟩ := popRef_rel L R (a := pre ++ x) (by simpa using hr) ho
      obtain ⟨s₂, h₂, hr₂⟩ := popTs_rel L R hr₁ hx
      have hpush := push_rel hr₂ Ls
      rcases hrr with rfl | ⟨r₀, rfl, hr₀⟩
      · refine ⟨(s₂.push Ls).pushOpd .botRef, ?_, ?_⟩
        · simp [checkInstr, checkFlat, Ctx.label, hl, hp, h₂, bind, Except.bind, pure,
            Except.pure]
        · simpa using pushOpd_rel (o₀ := .botRef) (o := .val (.ref ⟨false, r.typ⟩)) hpush trivial
      · refine ⟨(s₂.push Ls).push [.ref ⟨false, r₀.typ⟩], ?_, ?_⟩
        · simp [checkInstr, checkFlat, Ctx.label, hl, hp, h₂, bind, Except.bind, pure,
            Except.pure]
        · rw [push_single]
          simpa using pushOpd_rel (o₀ := .val (.ref ⟨false, r₀.typ⟩))
            (o := .val (.ref ⟨false, r.typ⟩)) hpush (matches_nonNull L hr₀)
  | poly _ hp => simp [← hI, stackPoly] at hp
  | brOnNullBot hl hm o ho =>
    cases hI
    obtain ⟨x, s₁, hp, hx, hr₁⟩ := pop_rel (a := pre ++ _) (by simpa using hr)
    obtain ⟨s₂, h₂, hr₂⟩ := popTs_rel L R hr₁ hm
    refine ⟨((s₂.push _).pushOpd .botRef), ?_, by simpa using pushOpd_rel (o₀ := .botRef) (o := .botRef) (push_rel hr₂ _) trivial⟩
    simp [checkInstr, checkFlat, Ctx.label, hl, popRef_botLike hp (ole_botLike hx ho), h₂, bind,
      Except.bind, pure, Except.pure]
  | _ => cases hI

omit L R in
theorem labelLastRef_of {l : Nat} {Ls : List BValType} {r : RefType Nat}
    (h : C.labels[l]? = some (Ls ++ [.ref r])) : C.labelLastRef l = .ok (Ls, .ref r) := by
  simp [Ctx.labelLastRef, Ctx.label, h, bind, Except.bind, pure, Except.pure]

include L R in
theorem stepRel_brOnNonNull (l : Nat) : StepRel C (.brOnNonNull l) := by
  intro ι ι' a b h pre s hr
  generalize hI : (Instr.brOnNonNull l : BInstr) = I at h
  cases h with
  | lift hT hm _ =>
    subst hI
    cases hT with
    | ext h => exact absurd (inScope_iff.mpr (hasType_inScope h)) (by simp [inScope])
    | plain hs => simp [plainScope] at hs
    | @brOnNonNull _ _ _ Ls t hl r hsub =>
      obtain ⟨r', rfl⟩ := R _ _ hsub
      obtain ⟨x, y, rfl, hx, hy⟩ := omatchesL_append_inv hm
      obtain ⟨o, rfl, ho⟩ := omatchesL_single_inv hy
      obtain ⟨rr, s₁, hp, hr₁, hrr⟩ := popRef_rel L R (a := pre ++ x) (by simpa using hr) ho
      obtain ⟨s₂, h₂, hr₂⟩ := popTs_rel L R hr₁ hx
      refine ⟨s₂.push _, ?_, by simpa using push_rel hr₂ _⟩
      rcases hrr with rfl | ⟨r₀, rfl, hr₀⟩
      · simp [checkInstr, checkFlat, labelLastRef_of hl, hp, h₂, bind, Except.bind, pure,
          Except.pure]
      · have hs : C.sub (.ref ⟨false, r₀.typ⟩) (.ref r') = true :=
          matches_sub L.refl (matches_trans L (matches_nonNull L hr₀) (.inr hsub))
        simp [checkInstr, checkFlat, labelLastRef_of hl, hp, hs, h₂, bind, Except.bind, pure,
          Except.pure]
  | poly _ hp => simp [← hI, stackPoly] at hp
  | @brOnNonNullBot _ _ _ Ls t _ hl ht hm o ho =>
    cases hI
    obtain ⟨r', rfl⟩ := ht
    obtain ⟨x, s₁, hp, hx, hr₁⟩ := pop_rel (a := pre ++ _) (by simpa using hr)
    obtain ⟨s₂, h₂, hr₂⟩ := popTs_rel L R hr₁ hm
    refine ⟨s₂.push Ls, ?_, by simpa using push_rel hr₂ Ls⟩
    simp [checkInstr, checkFlat, labelLastRef_of hl, popRef_botLike hp (ole_botLike hx ho), h₂,
      bind, Except.bind, pure, Except.pure]
  | _ => cases hI

end Steps

theorem flatOk_brNullFlat : FlatOk brNullFlat := by
  intro C L R i hn hp
  simp only [brNullFlat, Bool.or_eq_true] at hp
  rcases hp with h | h
  · exact flatOk_polyFlat L R hn h
  · cases i <;> simp at h
    · exact stepRel_brOnNull L R _
    · exact stepRel_brOnNonNull L R _

/-! ## Generic fragment inclusions -/

mutual

theorem fragC_mono {p q : BInstr → Bool} (hpq : ∀ i, nested i = false → p i = true → q i = true)
    (i : BInstr) (h : fragC p i = true) : fragC q i = true := by
  generalize hI : i = I at h ⊢
  cases hn : nested I
  · rw [fragC_flat hn] at h ⊢; exact hpq I hn h
  cases I <;> simp only [nested, Bool.false_eq_true] at hn
  case block _ _ b => simp only [fragC] at h ⊢; exact fragCL_mono hpq b h
  case loop _ _ b => simp only [fragC] at h ⊢; exact fragCL_mono hpq b h
  case «if» _ _ t e =>
    simp only [fragC, Bool.and_eq_true] at h ⊢
    exact ⟨fragCL_mono hpq t h.1, fragCL_mono hpq e h.2⟩
  case tryTable _ _ _ b => simp only [fragC] at h ⊢; exact fragCL_mono hpq b h
  case «try» _ _ b cs ca =>
    simp only [fragC, Bool.and_eq_true] at h ⊢
    refine ⟨⟨fragCL_mono hpq b h.1.1, fragCC_mono hpq cs h.1.2⟩, ?_⟩
    cases ca with
    | none => rfl
    | some c => simp only [fragCO] at h ⊢; exact fragCL_mono hpq c h.2
termination_by 2 * sizeOf i + 1
decreasing_by
  all_goals first
    | (simp_wf; subst hI; simp; omega)
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

theorem fragCL_mono {p q : BInstr → Bool}
    (hpq : ∀ i, nested i = false → p i = true → q i = true) (l : List BInstr)
    (h : fragCL p l = true) : fragCL q l = true := by
  generalize hI : l = I at h ⊢
  cases I with
  | nil => rfl
  | cons i is =>
    simp only [fragCL, Bool.and_eq_true] at h ⊢
    exact ⟨fragC_mono hpq i h.1, fragCL_mono hpq is h.2⟩
termination_by 2 * sizeOf l + 1
decreasing_by
  all_goals first
    | (simp_wf; subst hI; simp; omega)
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

theorem fragCC_mono {p q : BInstr → Bool}
    (hpq : ∀ i, nested i = false → p i = true → q i = true)
    (cs : List (Spelling.binary.Idx × List BInstr)) (h : fragCC p cs = true) :
    fragCC q cs = true := by
  generalize hI : cs = I at h ⊢
  cases I with
  | nil => rfl
  | cons c cs' =>
    obtain ⟨t, b⟩ := c
    simp only [fragCC, Bool.and_eq_true] at h ⊢
    exact ⟨fragCL_mono hpq b h.1, fragCC_mono hpq cs' h.2⟩
termination_by 2 * sizeOf (Instr.try (R := Spelling.binary) () none [] cs none)
decreasing_by
  all_goals first
    | (simp_wf; subst hI; simp; omega)
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

end

mutual

theorem fragF3_of_fragC {p : BInstr → Bool}
    (hp : ∀ i, nested i = false → p i = true → fragF3 i = true)
    (i : BInstr) (h : fragC p i = true) : fragF3 i = true := by
  generalize hI : i = I at h ⊢
  cases hn : nested I
  · rw [fragC_flat hn] at h; exact hp I hn h
  cases I <;> simp only [nested, Bool.false_eq_true] at hn
  case block _ _ b => simp only [fragC, fragF3] at h ⊢; exact fragF3L_of_fragCL hp b h
  case loop _ _ b => simp only [fragC, fragF3] at h ⊢; exact fragF3L_of_fragCL hp b h
  case «if» _ _ t e =>
    simp only [fragC, fragF3, Bool.and_eq_true] at h ⊢
    exact ⟨fragF3L_of_fragCL hp t h.1, fragF3L_of_fragCL hp e h.2⟩
  case tryTable _ _ _ b => simp only [fragC, fragF3] at h ⊢; exact fragF3L_of_fragCL hp b h
  case «try» _ _ b cs ca =>
    simp only [fragC, fragF3, Bool.and_eq_true] at h ⊢
    refine ⟨⟨fragF3L_of_fragCL hp b h.1.1, fragF3C_of_fragCC hp cs h.1.2⟩, ?_⟩
    cases ca with
    | none => rfl
    | some c => simp only [fragCO, fragF3O] at h ⊢; exact fragF3L_of_fragCL hp c h.2
termination_by 2 * sizeOf i + 1
decreasing_by
  all_goals first
    | (simp_wf; subst hI; simp; omega)
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

theorem fragF3L_of_fragCL {p : BInstr → Bool}
    (hp : ∀ i, nested i = false → p i = true → fragF3 i = true)
    (l : List BInstr) (h : fragCL p l = true) : fragF3L l = true := by
  generalize hI : l = I at h ⊢
  cases I with
  | nil => rfl
  | cons i is =>
    simp only [fragCL, fragF3L, Bool.and_eq_true] at h ⊢
    exact ⟨fragF3_of_fragC hp i h.1, fragF3L_of_fragCL hp is h.2⟩
termination_by 2 * sizeOf l + 1
decreasing_by
  all_goals first
    | (simp_wf; subst hI; simp; omega)
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

theorem fragF3C_of_fragCC {p : BInstr → Bool}
    (hp : ∀ i, nested i = false → p i = true → fragF3 i = true)
    (cs : List (Spelling.binary.Idx × List BInstr)) (h : fragCC p cs = true) :
    fragF3C cs = true := by
  generalize hI : cs = I at h ⊢
  cases I with
  | nil => rfl
  | cons c cs' =>
    obtain ⟨t, b⟩ := c
    simp only [fragCC, fragF3C, Bool.and_eq_true] at h ⊢
    exact ⟨fragF3L_of_fragCL hp b h.1, fragF3C_of_fragCC hp cs' h.2⟩
termination_by 2 * sizeOf (Instr.try (R := Spelling.binary) () none [] cs none)
decreasing_by
  all_goals first
    | (simp_wf; subst hI; simp; omega)
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

end

theorem fragBL_of_fragPL {l : List BInstr} (h : fragPL l = true) : fragBL l = true :=
  fragCL_mono (fun i _ h => by simp [brNullFlat, h]) l h

theorem fragF3L_of_fragBL {l : List BInstr} (h : fragBL l = true) : fragF3L l = true :=
  fragF3L_of_fragCL (fun i hn h => by
    cases i <;> simp_all [nested, brNullFlat, polyFlat, stackPoly, fragF3, fragF3Flat, fragF1,
      fragF0, inScope, plainScope]) l h

/-! ## Bodies and modules -/

theorem checkBody_completeBL {C : Ctx} (L : C.SubLaws) (R : C.RefUp) {n : Nat}
    {body : List BInstr} (hf : fragBL body = true) (h : BodyB C n body) :
    checkBody C n body = .ok () :=
  checkBody_completeC flatOk_brNullFlat L R hf h

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragBL`. -/
theorem checkModule_ok_iff_bodyBL {m : Module} {cd : Bool}
    (hF : ∀ c ∈ m.code, fragBL c.body = true) :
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
      checkBody_sound (fragF3L_of_fragBL (hF p.1 (mem_of_zipIdx hp'))) hb⟩
  · rintro ⟨hp, ht, hd, hb⟩
    have L := moduleCtx_subLaws (cd := cd) (checkTypes_wf ht)
    have R := moduleCtx_refUp m cd
    have hc : checkCodes m (moduleCtx m cd) m.code.zipIdx = .ok () :=
      checkCodes_of_mem fun p hp' => by
        obtain ⟨ps, rs, hft, hl, hB⟩ := hb p hp'
        exact checkCode_of_body hft hl
          (checkBody_completeBL (subLaws_body L _ _) (refUp_body R _ _)
            (hF p.1 (mem_of_zipIdx hp')) hB)
    rw [checkModule_ok_iff]
    refine ⟨hp, ?_⟩
    simp only [checkCovered, ht, hd, hc, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
