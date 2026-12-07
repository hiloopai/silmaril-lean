module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ParseLit.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # Proofs: the parsed `f32` constant module is the located template -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLocated

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower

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
  rw [ConstReloc.subType_inv (t0 := .f32) (Or.inr (Or.inr (Or.inl rfl))) hst]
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
  rw [ConstReloc.funcType_inv (t0 := .f32) (Or.inr (Or.inr (Or.inl rfl))) hs]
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
  rw [ConstLocs.dummy, f32LitAt_dummy] at hbody
  obtain ⟨lo, lop, li, lc, rfl⟩ := F32ParseLit.reloc_f32LitAt_inv hbody
  exact ⟨⟨l1, le, tl, l2, xl, tl', lv, asp, lo, lop, li⟩, lc,
    by simp [constF32AstAt, constF32Type, exportRunAt]⟩

theorem relocModule_constF32Ast (b : BitVec 32) :
    relocModule Loc.dummy (constModuleAst .f32 (Convert.floatLit .f32 b)) =
      constModuleAst .f32 (Convert.floatLit .f32 b) := by
  rw [← constF32AstAt_dummy]
  unfold constF32AstAt F32BodyElab.f32LitAt
  split <;> rfl

theorem constF32AstAt_of_sameUpToLoc (b : BitVec 32) {p : Module Loc}
    (h : SameUpToLoc p (constModuleAst .f32 (Convert.floatLit .f32 b))) :
    ∃ ls lc, p = constF32AstAt b ls lc := by
  apply constF32AstAt_of_reloc b
  rw [constF32AstAt_dummy, ← relocModule_constF32Ast b]
  exact (sameUpToLoc_iff Loc.dummy).mp h

theorem parseString_render_constF32_located (b : BitVec 32) :
    ∃ s ls lc, Render.render (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok s ∧
      parseString s = .ok (constF32AstAt b ls lc) := by
  obtain ⟨s, p, hr, hp, hrel⟩ := parseString_render_constF32 b
  have hr' : relocModule Loc.dummy p = constF32AstAt b .dummy Loc.dummy := by
    rw [constF32AstAt_dummy]; exact hrel
  obtain ⟨ls, lc, rfl⟩ := constF32AstAt_of_reloc b hr'
  exact ⟨s, ls, lc, hr, hp⟩

theorem sourcePrefix_constF32_located (b : BitVec 32) :
    ∃ ls lc, RoundTrip.sourcePrefix (constF32 b) = .ok (constF32AstAt b ls lc) := by
  obtain ⟨p, hp, hsame⟩ := sourcePrefix_constF32_sameUpToLoc b
  obtain ⟨ls, lc, rfl⟩ := constF32AstAt_of_sameUpToLoc b hsame
  exact ⟨ls, lc, hp⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLocated
