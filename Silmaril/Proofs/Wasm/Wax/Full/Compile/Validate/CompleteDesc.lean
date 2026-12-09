module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDesc.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Instr.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Types.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Names.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Decl
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.DeclBot
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Complete
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteTail
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteDead
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompletePoly
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteBrNull
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteConv
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteCast
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Link
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.SubLaws
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeWf
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms

public section

/-! # Completeness for the judgement with bottom types, on `fragGL`

`ref.get_desc x` preserves the state relation: the checker pushes `(ref (exact d))` when it
can show the operand exact, which is below what any derivation chose (`Ctx.DescLaws`).
Module contexts satisfy `Ctx.DescLaws` once `checkTypes` passes (`moduleCtx_descLaws`):
exact types are below inexact ones by reflexivity of the canonical classes, and the
descriptor clauses keep descriptor indices inside their recursion group. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

section Steps

variable {C : Ctx} (L : C.SubLaws) (R : C.RefUp) (D : C.DescLaws)

include D in
omit L R in
/-- The pushed descriptor type matches the declared one when the checker's exactness
implies the declared one. -/
theorem matches_desc {d : Nat} (hd : d < C.types.size) {b e : Bool} (he : e = true → b = true) :
    C.Matches (.ref ⟨false, if b then .exact d else .type d⟩)
      (.ref ⟨false, if e then .exact d else .type d⟩) := by
  cases e
  · cases b
    · exact .inl rfl
    · exact .inr (D.exactSub d false hd)
  · simp [he rfl]; exact .inl rfl

include L R D in
theorem stepRel_refGetDesc (x : Nat) : StepRel C (.refGetDesc x) := by
  intro ι ι' a b h pre s hr
  generalize hI : (Instr.refGetDesc x : BInstr) = I at h
  cases h with
  | lift hT hm _ =>
    subst hI
    cases hT with
    | ext h => exact absurd (inScope_iff.mpr (hasType_inScope h)) (by simp [inScope])
    | plain hs => simp [plainScope] at hs
    | @refGetDesc _ _ _ d e hty =>
      obtain ⟨fs, fin, sup, bd, hx⟩ := hty
      have hxs : x < C.types.size := by
        rcases Array.getElem?_eq_some_iff.mp hx with ⟨h, _⟩; exact h
      have hds : d < C.types.size := D.descRange x d _ hx rfl
      obtain ⟨o, rfl, ho⟩ := omatchesL_single_inv hm
      obtain ⟨rr, s₁, hp, hr₁, hrr⟩ := popRef_rel L R (a := pre) hr ho
      rcases hrr with rfl | ⟨r₀, rfl, hr₀⟩
      · refine ⟨s₁.push [.ref ⟨false, .exact d⟩], ?_, ?_⟩
        · simp [checkInstr, checkFlat, hx, hp, bind, Except.bind, pure, Except.pure]
        · rw [push_single]
          have := matches_desc D hds (b := true) (e := e) (fun _ => rfl)
          simpa using pushOpd_rel (o₀ := .val (.ref ⟨false, .exact d⟩))
            (o := .val (.ref ⟨false, if e then .exact d else .type d⟩)) hr₁ this
      · have hn : C.sub (.ref r₀) (refNullTo x) = true := by
          cases e
          · exact matches_sub L.refl hr₀
          · exact matches_sub L.refl (matches_trans L hr₀ (.inr (D.exactSub x true hxs)))
        refine ⟨s₁.push [.ref ⟨false, if C.sub (.ref r₀) (.ref ⟨true, .exact x⟩) then .exact d
          else .type d⟩], ?_, ?_⟩
        · simp [checkInstr, checkFlat, hx, hp, hn, bind, Except.bind, pure, Except.pure]
        · rw [push_single]
          have := matches_desc D hds (b := C.sub (.ref r₀) (.ref ⟨true, .exact x⟩)) (e := e)
            (fun he => by subst he; simpa using matches_sub L.refl hr₀)
          exact pushOpd_rel hr₁ this
  | poly _ hp => simp [← hI, stackPoly] at hp
  | _ => cases hI

end Steps

/-- The invariant of `fragGL`'s steps. -/
@[expose] def NullDesc (C : Ctx) : Prop := C.NullLaws ∧ C.DescLaws

theorem labelClosed_nullDesc : LabelClosed NullDesc :=
  fun _ _ h => ⟨labelClosed_nullLaws _ _ h.1, ⟨h.2.exactSub, h.2.descRange⟩⟩

theorem flatOk_descFlat : FlatOkOn NullDesc descFlat := by
  intro C L R N i hn hp
  simp only [descFlat, Bool.or_eq_true] at hp
  rcases hp with h | h
  · exact flatOk_castFlat L R N.1 hn h
  · cases i <;> simp at h
    exact stepRel_refGetDesc L R N.2 _

theorem fragGL_of_fragKL {l : List BInstr} (h : fragKL l = true) : fragGL l = true :=
  fragCL_mono (fun i _ h => by simp [descFlat, h]) l h

theorem fragF3L_of_fragGL {l : List BInstr} (h : fragGL l = true) : fragF3L l = true :=
  fragF3L_of_fragCL (fun i hn h => by
    cases i <;> simp_all [nested, descFlat, castFlat, convFlat, brNullFlat, polyFlat, stackPoly,
      fragF3, fragF3Flat, fragF1, fragF0, inScope, plainScope]) l h

/-! ## Module contexts -/

theorem checkGroups_descs {E : TypeEnv} {base : Nat} {g : BRecType} {gs : List BRecType}
    (h : checkGroups E base (g :: gs) = .ok ()) :
    checkRecGroupDescriptors base (g.map (·.2)) = true := by
  simp only [checkGroups] at h
  obtain ⟨u, -, h⟩ := ebind_ok' h
  by_cases hd : checkRecGroupDescriptors base (g.map (·.2)) = true
  · exact hd
  · simp [hd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- Accepted groups keep descriptor indices inside their group. -/
theorem checkGroups_descRange {E : TypeEnv} :
    ∀ {base : Nat} {gs : List BRecType}, checkGroups E base gs = .ok () →
      ∀ (i : Nat) (s : BSubType) (y : Nat), (gs.flatMap fun g => g.toList.map (·.2))[i]? = some s → s.descriptor = some y →
        y < base + (gs.flatMap fun g => g.toList.map (·.2)).length
  | _, [], _, i, s, _, hs, _ => by simp at hs
  | base, g :: gs, h, i, s, y, hs, hy => by
    have hr := (checkGroups_members h).2
    rw [List.flatMap_cons, List.getElem?_append] at hs
    split at hs
    · rename_i hi
      have hg := checkRecGroupDescriptors_iff.mp (checkGroups_descs h)
      simp only [List.length_map, Array.length_toList] at hi
      have hc := hg i (by simpa using hi)
      have hs' : (g.map (·.2))[i]'(by simpa using hi) = s := by
        simpa [List.getElem?_map, hi] using hs
      obtain ⟨d, hb, hd, -⟩ := hc.descriptor y (by rw [hs']; exact hy)
      have : y - base < (g.map (·.2)).size := by
        rcases Array.getElem?_eq_some_iff.mp hd with ⟨h, _⟩; exact h
      simp only [Array.size_map] at this
      simp only [List.flatMap_cons, List.length_append, List.length_map, Array.length_toList]
      omega
    · rename_i hi
      have := checkGroups_descRange hr (i - g.size) s y (by simpa using hs) hy
      simp only [List.flatMap_cons, List.length_append, List.length_map, Array.length_toList]
      omega

theorem moduleCtx_descLaws {m : Module} {cd : Bool} (ht : checkTypes m.types = .ok ()) :
    (moduleCtx m cd).DescLaws where
  exactSub x n hx := by
    have hc : x < (TypeEnv.ofGroups m.types).canon.size := by
      rw [ofGroups_canonSize]; simpa [moduleCtx] using hx
    simp [moduleCtx, TypeEnv.closure, TypeEnv.valSub, TypeEnv.refSub, TypeEnv.heapSub,
      TypeEnv.defSub, TypeEnv.defSubN, TypeEnv.eqv_refl hc]
  descRange x d s hx hd := by
    obtain ⟨u, h₁, -⟩ := ebind_ok' ht
    have hdefs : checkTypeDefs (m.types.map eraseRec) = .ok () := by cases u; exact h₁
    have hE := ofGroups_eraseRec m.types
    have hx' : ((m.types.map eraseRec).flatMap fun g => g.toList.map (·.2))[x]? = some s := by
      rw [← ofGroups_types_get, hE]; simpa [moduleCtx] using hx
    have := checkGroups_descRange hdefs x s d hx' hd
    simp only [Nat.zero_add] at this
    simp only [moduleCtx]
    rw [← hE]
    simpa [TypeEnv.ofGroups, eraseRec, Function.comp_def] using this

/-! ## Bodies and modules -/

theorem checkBody_completeGL {C : Ctx} (L : C.SubLaws) (R : C.RefUp) (N : C.NullLaws)
    (D : C.DescLaws) {n : Nat} {body : List BInstr} (hf : fragGL body = true)
    (h : BodyB C n body) : checkBody C n body = .ok () :=
  checkBody_completeCP labelClosed_nullDesc flatOk_descFlat L R ⟨N, D⟩ hf h

theorem descLaws_body {C : Ctx} (D : C.DescLaws) (ls : Array BValType) (rs : List BValType) :
    ({ C with locals := ls, returns := rs } : Ctx).DescLaws := ⟨D.exactSub, D.descRange⟩

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragGL`. -/
theorem checkModule_ok_iff_bodyGL {m : Module} {cd : Bool}
    (hF : ∀ c ∈ m.code, fragGL c.body = true) :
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
      checkBody_sound (fragF3L_of_fragGL (hF p.1 (mem_of_zipIdx hp'))) hb⟩
  · rintro ⟨hp, ht, hd, hb⟩
    have L := moduleCtx_subLaws (cd := cd) (checkTypes_wf ht)
    have R := moduleCtx_refUp m cd
    have N := moduleCtx_nullLaws m cd
    have D := moduleCtx_descLaws (cd := cd) ht
    have hc : checkCodes m (moduleCtx m cd) m.code.zipIdx = .ok () :=
      checkCodes_of_mem fun p hp' => by
        obtain ⟨ps, rs, hft, hl, hB⟩ := hb p hp'
        exact checkCode_of_body hft hl
          (checkBody_completeGL (subLaws_body L _ _) (refUp_body R _ _) (nullLaws_body N _ _)
            (descLaws_body D _ _) (hF p.1 (mem_of_zipIdx hp')) hB)
    rw [checkModule_ok_iff]
    refine ⟨hp, ?_⟩
    simp only [checkCovered, ht, hd, hc, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
