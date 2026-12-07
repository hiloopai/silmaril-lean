module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64ModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # Proofs: the parsed `i64` constant module is the located template -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ParseI64

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem cast_i64_inv {l l' : Loc} {i v : Instr Loc}
    (H : relocInstr l i = .mk (.cast v (.ascribed .i64)) l' {}) :
    ∃ v' lc, i = .mk (.cast v' (.ascribed .i64)) lc {} ∧ relocInstr l v' = v := by
  obtain ⟨d, lc, h⟩ := i
  simp only [relocInstr, Instr.mk.injEq] at H
  obtain ⟨hd, -, hh⟩ := H
  cases d <;> simp only [relocDesc, reduceCtorEq, InstrDesc.cast.injEq] at hd
  rename_i v' ct
  obtain ⟨hv, hct⟩ := hd
  cases ct <;> simp only [relocCastType, reduceCtorEq, CastType.ascribed.injEq] at hct
  rw [ConstReloc.valType_inv (Or.inr (Or.inl rfl)) hct]
  exact ⟨v', lc, by rw [ConstReloc.hints_inv hh], hv⟩

theorem constI64AstAt_of_reloc (b : BitVec 64) {p : Module Loc}
    (H : relocModule Loc.dummy p = constI64AstAt b .dummy Loc.dummy) :
    ∃ ls lc, p = constI64AstAt b ls lc := by
  rcases p with _ | ⟨⟨d1, l1⟩, _ | ⟨⟨d2, l2⟩, _ | ⟨f3, p⟩⟩⟩ <;>
    simp only [relocModule, relocLocatedFields, relocLocatedField, constI64AstAt, reduceCtorEq,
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
  rw [ConstReloc.subType_inv (Or.inr (Or.inl rfl)) hst]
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
  rw [ConstReloc.funcType_inv (Or.inr (Or.inl rfl)) hs]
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
  unfold i64LitAt at hbody
  obtain ⟨v', lc, rfl, hv'⟩ := cast_i64_inv hbody
  unfold intLitAt64 at hv'
  split at hv'
  · rename_i hneg
    obtain ⟨lo, lop, li, rfl⟩ := ConstReloc.neg_inv hv'
    exact ⟨⟨l1, le, tl, l2, xl, tl', lv, asp, lo, lop, li⟩, lc,
      by simp [constI64AstAt, constI64Type, i64LitAt, intLitAt64, exportRunAt, hneg]⟩
  · rename_i hneg
    obtain ⟨lo, rfl⟩ := ConstReloc.int_inv hv'
    exact ⟨⟨l1, le, tl, l2, xl, tl', lv, asp, lo, lo, lo⟩, lc,
      by simp [constI64AstAt, constI64Type, i64LitAt, intLitAt64, exportRunAt, hneg]⟩

theorem relocModule_constI64Ast (b : BitVec 64) :
    relocModule Loc.dummy (constModuleAst .i64 (Convert.intLit .i64 b)) =
      constModuleAst .i64 (Convert.intLit .i64 b) := by
  rw [← constI64AstAt_dummy]
  unfold constI64AstAt i64LitAt intLitAt64
  split <;> rfl

theorem constI64AstAt_of_sameUpToLoc (b : BitVec 64) {p : Module Loc}
    (h : SameUpToLoc p (constModuleAst .i64 (Convert.intLit .i64 b))) :
    ∃ ls lc, p = constI64AstAt b ls lc := by
  apply constI64AstAt_of_reloc b
  rw [constI64AstAt_dummy, ← relocModule_constI64Ast b]
  exact (sameUpToLoc_iff Loc.dummy).mp h

theorem parseString_render_constI64_located (b : BitVec 64) :
    ∃ s ls lc, Render.render (constModuleAst .i64 (Convert.intLit .i64 b)) = .ok s ∧
      parseString s = .ok (constI64AstAt b ls lc) := by
  obtain ⟨s, p, hr, hp, hrel⟩ := parseString_render_constI64 b
  have hr' : relocModule Loc.dummy p = constI64AstAt b .dummy Loc.dummy := by
    rw [constI64AstAt_dummy]; exact hrel
  obtain ⟨ls, lc, rfl⟩ := constI64AstAt_of_reloc b hr'
  exact ⟨s, ls, lc, hr, hp⟩

theorem sourcePrefix_constI64_located (b : BitVec 64) :
    ∃ ls lc, RoundTrip.sourcePrefix (constI64 b) = .ok (constI64AstAt b ls lc) := by
  obtain ⟨p, hp, hsame⟩ := sourcePrefix_constI64_sameUpToLoc b
  obtain ⟨ls, lc, rfl⟩ := constI64AstAt_of_sameUpToLoc b hsame
  exact ⟨ls, lc, hp⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ParseI64
