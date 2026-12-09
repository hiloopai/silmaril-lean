module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F64ParseLocated.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # Proofs: the parsed `f64` constant module is the located template -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F64ParseLocated

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated
open Silmaril.Wasm.Wax.Full.Decompile.Param.F64ParseLocated

theorem constF64AstAt_dummy (b : BitVec 64) :
    constF64AstAt b .dummy = constModuleAst .f64 (Convert.floatLit .f64 b) := by
  rw [floatLit_f64]
  simp only [constModuleAst, typeName_zero, funcName_zero]
  unfold constF64AstAt signedFloatAt signedFloat
  split <;> with_unfolding_all rfl

theorem constF64AstAt_of_reloc (b : BitVec 64) {p : Module Loc}
    (H : relocModule Loc.dummy p = constF64AstAt b .dummy) :
    ∃ ls, p = constF64AstAt b ls := by
  rcases p with _ | ⟨⟨d1, l1⟩, _ | ⟨⟨d2, l2⟩, _ | ⟨f3, p⟩⟩⟩ <;>
    simp only [relocModule, relocLocatedFields, relocLocatedField, constF64AstAt, reduceCtorEq,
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
  rw [ConstReloc.subType_inv (t0 := .f64) (Or.inr (Or.inr (Or.inr rfl))) hst]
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
  rw [ConstReloc.funcType_inv (t0 := .f64) (Or.inr (Or.inr (Or.inr rfl))) hs]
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
  rw [ConstLocs.dummy, signedFloatAt_dummy] at hbody
  obtain ⟨lo, lop, li, rfl⟩ := reloc_signedFloat_inv hbody
  exact ⟨⟨l1, le, tl, l2, xl, tl', lv, asp, lo, lop, li⟩,
    by simp [constF64AstAt, constF64Type, exportRunAt]⟩

theorem relocModule_constF64Ast (b : BitVec 64) :
    relocModule Loc.dummy (constModuleAst .f64 (Convert.floatLit .f64 b)) =
      constModuleAst .f64 (Convert.floatLit .f64 b) := by
  rw [← constF64AstAt_dummy]
  unfold constF64AstAt signedFloatAt
  split <;> rfl

theorem constF64AstAt_of_sameUpToLoc (b : BitVec 64) {p : Module Loc}
    (h : SameUpToLoc p (constModuleAst .f64 (Convert.floatLit .f64 b))) :
    ∃ ls, p = constF64AstAt b ls := by
  apply constF64AstAt_of_reloc b
  rw [constF64AstAt_dummy, ← relocModule_constF64Ast b]
  exact (sameUpToLoc_iff Loc.dummy).mp h

theorem parseString_render_constF64_located (b : BitVec 64) :
    ∃ s ls, Render.render (constModuleAst .f64 (Convert.floatLit .f64 b)) = .ok s ∧
      parseString s = .ok (constF64AstAt b ls) := by
  obtain ⟨s, p, hr, hp, hrel⟩ := parseString_render_constF64 b
  have hr' : relocModule Loc.dummy p = constF64AstAt b .dummy := by
    rw [constF64AstAt_dummy]; exact hrel
  obtain ⟨ls, rfl⟩ := constF64AstAt_of_reloc b hr'
  exact ⟨s, ls, hr, hp⟩

theorem sourcePrefix_constF64_located (b : BitVec 64) :
    ∃ ls, RoundTrip.sourcePrefix (constF64 b) = .ok (constF64AstAt b ls) := by
  obtain ⟨p, hp, hsame⟩ := sourcePrefix_constF64_sameUpToLoc b
  obtain ⟨ls, rfl⟩ := constF64AstAt_of_sameUpToLoc b hsame
  exact ⟨ls, hp⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F64ParseLocated
