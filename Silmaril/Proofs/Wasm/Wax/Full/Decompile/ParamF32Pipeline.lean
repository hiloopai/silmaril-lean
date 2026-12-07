module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ParseLower.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # Proofs: the parsed `f32` constant module is the located template, and the pipeline -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32Pipeline

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower

theorem hints_of_isEmpty {h : Hints} (H : Lower.Hints.isEmpty h = true) : h = {} := by
  obtain ⟨a, b, c⟩ := h
  simp only [Lower.Hints.isEmpty, Bool.and_eq_true, Option.isNone_iff_eq_none] at H
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := H
  rfl

theorem isEmpty_iff_eq_empty (h : Hints) : Lower.Hints.isEmpty h = true ↔ h = {} := by
  constructor
  · exact hints_of_isEmpty
  · rintro rfl; rfl

theorem f32LitAt_of_reloc (b : BitVec 32) {i : Instr Loc}
    (H : relocInstr Loc.dummy i = F32BodyElab.f32LitAt b Loc.dummy Loc.dummy Loc.dummy Loc.dummy) :
    ∃ lo lop li lc, i = F32BodyElab.f32LitAt b lo lop li lc := by
  unfold F32BodyElab.f32LitAt at H ⊢
  split at H
  · rename_i hn
    obtain ⟨li, hi, lop, lo, hl, lc, hc, rfl, hhl, hhc⟩ := F32ParseLower.reloc_f32NegCastAt_inv H
    obtain rfl := hints_of_isEmpty hhl
    obtain rfl := hints_of_isEmpty hhc
    have hhi : relocHints Loc.dummy hi = {} := by
      simp only [F32NegCastDispatch.f32NegCastAt, F32NegCastDispatch.negFloatAt, relocInstr,
        relocDesc, Instr.mk.injEq, InstrDesc.cast.injEq, InstrDesc.unOp.injEq] at H
      exact H.1.1.1.2.2.2
    obtain rfl := ConstReloc.hints_inv hhi
    exact ⟨lo, lop, li, lc, by simp [hn]⟩
  · rename_i hn
    obtain ⟨lo, hl, lc, hc, rfl, hhl, hhc⟩ := F32ParseLower.reloc_f32CastAt_inv H
    obtain rfl := hints_of_isEmpty hhl
    obtain rfl := hints_of_isEmpty hhc
    exact ⟨lo, lo, lo, lc, by simp [hn]⟩

theorem constF32AstAt_of_reloc (b : BitVec 32) {p : Module Loc}
    (H : relocModule Loc.dummy p = constF32AstAt b .dummy Loc.dummy) :
    ∃ ls lc, p = constF32AstAt b ls lc := by
  rcases p with _ | ⟨⟨d1, l1⟩, _ | ⟨⟨d2, l2⟩, _ | ⟨f3, p⟩⟩⟩ <;>
    simp only [relocModule, relocLocatedFields, relocLocatedField, constF32AstAt, reduceCtorEq,
      List.cons.injEq, Located.mk.injEq, and_false, List.nil_eq] at H
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, -⟩ := H
  cases d1 <;> simp only [relocField, reduceCtorEq, ModuleField.type_.injEq] at h1
  cases d2 <;> simp only [relocField, reduceCtorEq] at h2
  rename_i r x t sg bd as
  obtain ⟨lb, body⟩ := bd
  simp only [ModuleField.func.injEq, Prod.mk.injEq] at h2
  obtain ⟨hx, ht, hs, ⟨hlb, hbody⟩, has⟩ := h2
  simp only [relocRecType, List.map_eq_singleton_iff] at h1
  obtain ⟨⟨⟨⟨tn, tl⟩, st⟩, le⟩, rfl, he⟩ := h1
  simp only [relocIdent, Located.mk.injEq, Prod.mk.injEq] at he
  obtain ⟨⟨⟨rfl, -⟩, hst⟩, -⟩ := he
  rw [ConstReloc.subType_inv (Or.inr (Or.inr (Or.inl rfl))) hst]
  obtain ⟨xn, xl⟩ := x
  simp only [relocIdent, Located.mk.injEq] at hx
  obtain ⟨rfl, -⟩ := hx
  cases t with
  | none => simp at ht
  | some t =>
  obtain ⟨tn', tl'⟩ := t
  simp only [Option.map_some, Option.some.injEq, relocIdent, Located.mk.injEq] at ht
  obtain ⟨rfl, -⟩ := ht
  cases sg with
  | none => simp at hs
  | some sg =>
  simp only [Option.map_some, Option.some.injEq] at hs
  rw [ConstReloc.funcType_inv (Or.inr (Or.inr (Or.inl rfl))) hs]
  cases lb with
  | some _ => simp at hlb
  | none =>
  simp only [List.map_eq_singleton_iff] at has
  obtain ⟨⟨an, av, ag, asp⟩, rfl, ha⟩ := has
  simp only [exportRunAt, relocAttribute, Attribute.mk.injEq, Option.map_eq_none_iff] at ha
  obtain ⟨rfl, hv, rfl, -⟩ := ha
  cases av with
  | none => simp [relocOptInstr] at hv
  | some v =>
  simp only [relocOptInstr, Option.some.injEq] at hv
  obtain ⟨lv, rfl⟩ := ConstReloc.string_inv hv
  rcases body with _ | ⟨i, _ | ⟨_, _⟩⟩ <;> simp [relocInstrs] at hbody
  obtain ⟨lo, lop, li, lc, rfl⟩ := f32LitAt_of_reloc b hbody
  exact ⟨⟨l1, le, tl, l2, xl, tl', lv, asp, lo, lop, li⟩, lc,
    by simp [constF32AstAt, constF32Type, exportRunAt]⟩

theorem relocModule_constF32Ast (b : BitVec 32) :
    relocModule Loc.dummy (constModuleAst .f32 (Convert.floatLit .f32 b)) =
      constModuleAst .f32 (Convert.floatLit .f32 b) := by
  rw [← F32ModuleLower.constF32AstAt_dummy]
  unfold constF32AstAt F32BodyElab.f32LitAt F32NegCastDispatch.f32NegCastAt
    F32NegCastDispatch.negFloatAt F32CastDispatch.f32CastAt
  split <;> rfl

theorem constF32AstAt_of_sameUpToLoc (b : BitVec 32) {p : Module Loc}
    (h : SameUpToLoc p (constModuleAst .f32 (Convert.floatLit .f32 b))) :
    ∃ ls lc, p = constF32AstAt b ls lc := by
  apply constF32AstAt_of_reloc b
  rw [F32ModuleLower.constF32AstAt_dummy, ← relocModule_constF32Ast b]
  exact (sameUpToLoc_iff Loc.dummy).mp h

theorem sourcePrefix_constF32_located (b : BitVec 32) :
    ∃ ls lc, RoundTrip.sourcePrefix (constF32 b) = .ok (constF32AstAt b ls lc) := by
  obtain ⟨p, hp, hsame⟩ := sourcePrefix_constF32_sameUpToLoc b
  obtain ⟨ls, lc, rfl⟩ := constF32AstAt_of_sameUpToLoc b hsame
  exact ⟨ls, lc, hp⟩

theorem pipeline_constF32 (b : BitVec 32) :
    RoundTrip.pipeline (constF32 b) = .ok (constF32 b) := by
  obtain ⟨ls, lc, hp⟩ := sourcePrefix_constF32_located b
  unfold RoundTrip.pipeline
  rw [hp]
  exact F32ModuleLower.compileCore_constF32AstAt b ls lc

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32Pipeline
