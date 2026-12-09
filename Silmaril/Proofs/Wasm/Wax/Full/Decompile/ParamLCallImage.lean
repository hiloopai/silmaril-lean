module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallImage.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallCycle.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Thms

/-! # Proofs for the production byte and decoded images of the direct-call family -/

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallImage

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Conditions
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.LCallImage
open Silmaril.Wasm.Binary.Core.Decode (decodeModule)

private theorem occ_tree {t : Silmaril.Wasm.IntType} {n : Nat} (e : LCTree t n) :
    occInstr e.wax = [] := by
  induction e with
  | «local» k => simp [LCTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]
  | lit b =>
    cases t <;> simp only [LCTree.wax, litWax, signed, ascribed] <;> split <;>
      simp [Convert.mk, Convert.L, Located.noLoc, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]
  | bin o a b ha hb =>
    simp only [LCTree.wax, binBody]
    split <;> simp [Convert.mk, Convert.method, Instr.noLoc, Instr.ofDesc, occInstr, occDesc,
      occInstrs, ha, hb]
  | call j a b ha hb =>
    simp [LCTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc, occInstrs, ha, hb]

private theorem occ_body (f : LCFn) : occInstrs (lcWax f) = [] := by
  have empty (is : List (Instr Loc)) : occInstrs is = [] ↔ ∀ i ∈ is, occInstr i = [] := by
    induction is with
    | nil => simp [occInstrs]
    | cons i is ih => simp [occInstrs, ih]
  rw [empty]
  simp only [lcWax, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons]
  simp [DStmt.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc, occOptInstr, occ_tree]

variable {fs gs : List (String × LCFn)} {src dst : ByteArray} {p : Module Loc}

theorem openConds_lcAst (hs : SameUpToLoc p (lcAst fs)) : Pipeline.openConds p = [] := by
  apply openConds_of_sameUpToLoc hs
  have fields (xs : List ((String × LCFn) × Nat)) :
      occLocatedFields (xs.map fun (q, i) => lcFnField i q.2 q.1) = [] := by
    induction xs with
    | nil => simp [occLocatedFields]
    | cons x xs ih =>
      rcases x with ⟨q, i⟩
      rw [List.map_cons, occLocatedFields, ih]
      simp [lcFnField, Convert.L, Located.noLoc, occLocatedField, occField, occ_body,
        occAttrs, occAttr, Convert.stringAttr, occOptInstr, Convert.mk, Instr.noLoc, Instr.ofDesc,
        occInstr, occDesc]
  simp [lcAst, occModule, occLocatedFields, binTypeField, Convert.L, Located.noLoc,
    occLocatedField, occField, fields]

theorem compile_of_parse (ht : LCTyped fs) (hn : (fs.map Prod.fst).Nodup)
    (hp : parseBytes src = .ok p) (hs : SameUpToLoc p (lcAst fs)) :
    Pipeline.compile {} src = (Binary.outputBytes (lcOutput fs)).mapError .encode := by
  rw [OneFuncWriter.compile_of_parse hp (openConds_lcAst hs), pipeline_lcAst_total fs ht hn p hs]
  rfl

theorem render_source (hf : Admissible fs) :
    ∃ s, Render.render (lcAst fs) = .ok s ∧ Source s.toUTF8 fs := by
  obtain ⟨s, p, hr, hp, hs⟩ := CExprLCall.parseBytes_render_lcAst_same fs
  exact ⟨s, hr, hf, p, hp, hs⟩

theorem compile_total (h : Source src fs) :
    ∃ b, Pipeline.compile {} src = .ok b ∧ Binary.outputBytes (lcOutput fs) = .ok b ∧
      decodeModule b = .ok (lcMod fs) ∧ Convert.decompileBytes b = .ok (lcAst fs) := by
  obtain ⟨hf, p, hp, hs⟩ := h
  obtain ⟨_, _, b, _, _, _, _, hw, hd, ha⟩ :=
    LCallCycle.decompileBytes_render_lcAst_total fs hf.typed hf.names hf.count hf.locals
      hf.funcSize hf.exportSize hf.codeSize hf.nameSize
  refine ⟨b, ?_, hw, hd, ha⟩
  rw [compile_of_parse hf.typed hf.names hp hs, hw]
  rfl

theorem compile_eq_iff (hx : Source src fs) (hy : Source dst gs) :
    Pipeline.compile {} src = Pipeline.compile {} dst ↔ lcAst fs = lcAst gs := by
  constructor
  · intro h
    obtain ⟨b, hb, _, _, hf⟩ := compile_total hx
    obtain ⟨c, hc, _, _, hg⟩ := compile_total hy
    have hbc : b = c := Except.ok.inj (hb.symm.trans (h.trans hc))
    rw [hbc, hg] at hf
    exact (Except.ok.inj hf).symm
  · intro h
    obtain ⟨hf, p, hp, hs⟩ := hx
    obtain ⟨_, q, hq, ht⟩ := hy
    rw [← h] at ht
    rw [compile_of_parse hf.typed hf.names hp hs, compile_of_parse hf.typed hf.names hq ht]

theorem byte_image (b : ByteArray) :
    (∃ src fs, Source src fs ∧ Pipeline.compile {} src = .ok b) ↔
      ∃ fs, Admissible fs ∧ Binary.outputBytes (lcOutput fs) = .ok b := by
  constructor
  · rintro ⟨src, fs, h, hb⟩
    obtain ⟨c, hc, hw, _⟩ := compile_total h
    rw [Except.ok.inj (hc.symm.trans hb)] at hw
    exact ⟨fs, h.1, hw⟩
  · rintro ⟨fs, hf, hw⟩
    obtain ⟨s, _, h⟩ := render_source hf
    obtain ⟨c, hc, hwc, _⟩ := compile_total h
    rw [Except.ok.inj (hwc.symm.trans hw)] at hc
    exact ⟨s.toUTF8, fs, h, hc⟩

theorem decode_image (m : Silmaril.Wasm.Module) :
    (∃ src fs b, Source src fs ∧ Pipeline.compile {} src = .ok b ∧ decodeModule b = .ok m) ↔
      ∃ fs, Admissible fs ∧ lcMod fs = m := by
  constructor
  · rintro ⟨src, fs, b, h, hb, hd⟩
    obtain ⟨c, hc, _, hm, _⟩ := compile_total h
    rw [Except.ok.inj (hc.symm.trans hb), hd] at hm
    exact ⟨fs, h.1, (Except.ok.inj hm).symm⟩
  · rintro ⟨fs, hf, rfl⟩
    obtain ⟨s, _, h⟩ := render_source hf
    obtain ⟨b, hb, _, hm, _⟩ := compile_total h
    exact ⟨s.toUTF8, fs, b, h, hb, hm⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallImage
