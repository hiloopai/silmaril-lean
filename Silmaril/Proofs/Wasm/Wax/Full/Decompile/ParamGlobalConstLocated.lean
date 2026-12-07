module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstSourceFull.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms

@[expose] public section

/-! # Proofs: the parsed immutable `i32` global-read module is the located template -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem names_zero : Convert.typeName 0 = "t_0" ∧ Convert.funcName 0 = "f_0" ∧
    Convert.globalName 0 = "g_0" := by
  refine ⟨typeName_zero, funcName_zero, ?_⟩
  simp only [Convert.globalName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]
  rfl

theorem gConstAstAt_dummy (b : BitVec 32) : gConstAstAt b .dummy .dummy = gConstAst b := by
  obtain ⟨h1, h2, h3⟩ := names_zero
  unfold gConstAstAt gConstAst
  simp only [Convert.L, Convert.ident, Convert.mk, Convert.stringAttr, h1, h2, h3]
  have e : Convert.unascribe (Convert.intLit .i32 b) =
      intLitAt b Loc.dummy Loc.dummy Loc.dummy := by
    have e0 : Convert.intLit .i32 b =
        if b.toInt < 0 then Convert.mk (.unOp (Convert.L .neg)
          (Convert.mk (.int (toString (-b.toInt).toNat))))
        else Convert.mk (.int (toString b.toInt.toNat)) := rfl
    rw [e0]
    unfold intLitAt
    split <;> rfl
  rw [e]
  rfl

theorem get_inv {l l' l'' : Loc} {i : Instr Loc} {n : String}
    (H : relocInstr l i = .mk (.get ⟨n, l'⟩) l'' {}) :
    ∃ le li, i = .mk (.get ⟨n, li⟩) le {} := by
  obtain ⟨d, le, h⟩ := i
  simp only [relocInstr, Instr.mk.injEq] at H
  obtain ⟨hd, -, hh⟩ := H
  cases d <;> simp only [relocDesc, reduceCtorEq, InstrDesc.get.injEq] at hd
  rename_i x
  obtain ⟨xn, xl⟩ := x
  simp only [relocIdent, Located.mk.injEq] at hd
  obtain ⟨rfl, -⟩ := hd
  exact ⟨le, xl, by rw [ConstReloc.hints_inv hh]⟩

theorem lit_inv (b : BitVec 32) {l : Loc} {i : Instr Loc}
    (H : relocInstr l i = intLitAt b Loc.dummy Loc.dummy Loc.dummy) :
    ∃ lo lop li, i = intLitAt b lo lop li := by
  unfold intLitAt at H ⊢
  split at H
  · rename_i hneg
    obtain ⟨lo, lop, li, rfl⟩ := ConstReloc.neg_inv H
    exact ⟨lo, lop, li, by simp [hneg]⟩
  · rename_i hneg
    obtain ⟨lo, rfl⟩ := ConstReloc.int_inv H
    exact ⟨lo, lo, lo, by simp [hneg]⟩

theorem gConstAstAt_of_reloc (b : BitVec 32) {p : Module Loc}
    (H : relocModule Loc.dummy p = gConstAstAt b .dummy .dummy) :
    ∃ ls gl, p = gConstAstAt b ls gl := by
  rcases p with _ | ⟨⟨d1, l1⟩, _ | ⟨⟨d2, l2⟩, _ | ⟨⟨d3, l3⟩, _ | ⟨f4, p⟩⟩⟩⟩ <;>
    simp only [relocModule, relocLocatedFields, relocLocatedField, gConstAstAt, reduceCtorEq,
      List.cons.injEq, Located.mk.injEq, and_false, List.nil_eq] at H
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, -⟩ := H
  -- the type field
  cases d1 <;> simp only [relocField, reduceCtorEq, ModuleField.type_.injEq] at h1
  simp only [relocRecType, List.map_eq_singleton_iff] at h1
  obtain ⟨⟨⟨⟨tn, tl⟩, st⟩, le⟩, rfl, he⟩ := h1
  simp only [relocIdent, Located.mk.injEq, Prod.mk.injEq] at he
  obtain ⟨⟨⟨rfl, -⟩, hst⟩, -⟩ := he
  rw [ConstReloc.subType_inv (Or.inl rfl) hst]
  -- the global field
  cases d2 <;> simp only [relocField, reduceCtorEq, ModuleField.global.injEq] at h2
  rename_i gx gm gt ginit gas
  obtain ⟨hgx, rfl, hgt, hginit, hgas⟩ := h2
  obtain ⟨gxn, gxl⟩ := gx
  simp only [relocIdent, Located.mk.injEq] at hgx
  obtain ⟨rfl, -⟩ := hgx
  cases gt with
  | none => simp at hgt
  | some gt =>
  simp only [Option.map_some, Option.some.injEq] at hgt
  rw [ConstReloc.valType_inv (Or.inl rfl) hgt]
  cases gas with
  | cons _ _ => simp at hgas
  | nil =>
  obtain ⟨lo, lop, li, rfl⟩ := lit_inv b hginit
  -- the function field
  cases d3 <;> simp only [relocField, reduceCtorEq] at h3
  rename_i x t sg bd as
  obtain ⟨lb, body⟩ := bd
  simp only [ModuleField.func.injEq, Prod.mk.injEq] at h3
  obtain ⟨hx, ht, hs, ⟨hlb, hbody⟩, has⟩ := h3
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
  rw [ConstReloc.funcType_inv (Or.inl rfl) hs]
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
  obtain ⟨ge, gi, rfl⟩ := get_inv hbody
  exact ⟨⟨l1, le, tl, l3, xl, tl', lv, asp, lo, lop, li⟩, ⟨l2, gxl, ge, gi⟩,
    by simp [gConstAstAt, exportRunAt]⟩

theorem gConstAstAt_of_sameUpToLoc (b : BitVec 32) {p : Module Loc}
    (h : SameUpToLoc p (gConstAst b)) : ∃ ls gl, p = gConstAstAt b ls gl := by
  apply gConstAstAt_of_reloc b
  have hd : relocModule Loc.dummy (gConstAstAt b .dummy .dummy) = gConstAstAt b .dummy .dummy := by
    unfold gConstAstAt intLitAt
    split <;> rfl
  rw [← hd, gConstAstAt_dummy]
  exact (sameUpToLoc_iff Loc.dummy).mp h

theorem sourcePrefix_located (b : BitVec 32) :
    ∃ ls gl, RoundTrip.sourcePrefix (gConstI32 b) = .ok (gConstAstAt b ls gl) := by
  obtain ⟨p, hp, hsame⟩ := sourcePrefix_gConstI32 b
  obtain ⟨ls, gl, rfl⟩ := gConstAstAt_of_sameUpToLoc b hsame
  exact ⟨ls, gl, hp⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated
