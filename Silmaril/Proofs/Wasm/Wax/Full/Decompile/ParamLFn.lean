module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDFn
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeDriver.Defs

@[expose] public section

/-! # Proofs: decompile and AST of the `LFn` subprofile

* `ty_toXL`, `allTy`, `typesOk_l`: every `LTree` leaf is a local of type `t`, so `XTrees`' typing
  holds and `decompile_xtreesModL` applies (`decompile_l`).
* `pw_toXL`, `ast_l`: an `LTree` is printed with no prefix, so the AST is the two-parameter `run`
  module over `lStmts f`. The declarations come from `DFn`'s `declsOf_d` (read-only). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LFnP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem ty_toXL (t : IntType) (n : Nat) (ps : List Silmaril.Wasm.NumType) (sigs : List NumSig)
    (hl : ∀ k : Fin n, ps[k.val]? = some (.int t)) :
    ∀ a : LTree n, (a.toX t).ty? ps sigs = some (.int t)
  | .local k => hl k
  | .bin o a b => by
    simp [LTree.toX, XTree.ty?, ty_toXL t n ps sigs hl a, ty_toXL t n ps sigs hl b]

theorem allTy (t : IntType) (nl : Nat) (k : Fin (2 + nl)) :
    (([.int t, .int t] : List Silmaril.Wasm.NumType) ++ List.replicate nl (.int t))[k.val]? =
      some (.int t) := by
  have hk := k.isLt
  rcases hr : k.val with _ | _ | j
  · rfl
  · rfl
  · rw [hr] at hk; simp [List.getElem?_replicate]; omega

theorem typesOk_l (f : LFn) : xtypesOkL [("run", f.toX)] = true := by
  simp only [xtypesOkL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · rw [List.all_eq_true]
    intro w hw
    simp only [LFn.toX, List.mem_map] at hw
    obtain ⟨⟨k, a⟩, _, rfl⟩ := hw
    simp only [xsetOk, LFn.toX,
      Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DFnP.localTy_d f.t f.nl k.val k.isLt,
      beq_iff_eq]
    exact ty_toXL f.t _ _ _ (allTy f.t f.nl) a
  · exact ty_toXL f.t _ _ _ (allTy f.t f.nl) f.e

theorem decompile_l (f : LFn) :
    Convert.decompile (lMod f) = .ok (xtreesAstL [("run", f.toX)]) :=
  decompile_xtreesModL _ (by simp) (by simp)
    (by intro p hp; simp at hp; subst hp; simpa [LFn.toX] using f.bounded) (typesOk_l f)

theorem pw_toXL (t : IntType) {n : Nat} : ∀ a : LTree n, (a.toX t).pw = ([], a.wax)
  | .local _ => rfl
  | .bin o a b => by
    simp only [LTree.toX, XTree.pw, pw_toXL t a, pw_toXL t b, LTree.wax]
    rfl

theorem ast_l (f : LFn) :
    xtreesAstL [("run", f.toX)] = boundModuleAst f.t ((lStmts f).map (LStmt.wax f.t)) := by
  have hs : declsOf 2 (List.replicate f.nl (.int f.t)) ++ f.toX.toB.stmts =
      (lStmts f).map (LStmt.wax f.t) := by
    have hd : declsOf 2 (List.replicate f.nl (.int f.t)) =
        ((List.range f.nl).map (fun j => (LStmt.decl (2 + j) : LStmt (2 + f.nl)))).map
          (LStmt.wax f.t) := by
      rw [Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DFnP.declsOf_d]
      simp [List.map_map, Function.comp_def, DStmt.wax, LStmt.wax]
    simp only [lStmts, List.map_append, hd, List.append_assoc]
    congr 1
    simp only [XFnL.toB, LFn.toX, List.flatMap_map, List.map_cons, List.map_nil]
    congr 1
    · induction f.ws with
      | nil => rfl
      | cons w ws ih =>
        simp only [List.map_cons, List.flatMap_cons, ih]
        simp [xsetStmts, pw_toXL, LStmt.wax, setWax]
    · simp [XTree.stmts, pw_toXL, LStmt.wax]
  unfold xtreesAstL
  rw [← hs]
  rfl

theorem lStmts_dlBody (f : LFn) :
    (lStmts f).map (LStmt.wax f.t) = dlBody f.t f.nl (f.ws.map fun w => (w.1.val, w.2)) f.e := by
  simp [lStmts, dlBody, dDeclIdx, LStmt.wax, List.map_map, Function.comp_def, DStmt.wax]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LFnP
