module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTrees.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtText.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

@[expose] public section

/-! # Proofs: the source prefix on the parameter-write subprofile

* `ty_toX`: an embedded `OpTree` has type `int t` over the parameters `[int t, int t]`.
* `pw_toX`: its conversion has no statement prefix, and its expression is `OpTree.wax`. An
  integer binary operator has no folding hazard, so production's cut keeps both operands
  inline.
* `typesOk_pw`: the module satisfies `xtypesOkL`. Every write targets parameter `k < 2` with
  the tree's type.
* `ast_pw`: the decompiler's expected AST `xtreesAstL` is the parse lane's
  `boundModuleAst t ((pwStmts ws e).map …)`.
* `sourcePrefix_pw`: composes `decompile_xtreesModL` with the parse lane's
  `parseString_render_gstmts`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreeSourceP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem ty_toX (t : IntType) (sigs : List NumSig) :
    ∀ a : OpTree, (a.toX t).ty? [.int t, .int t] sigs = some (.int t)
  | .param k => by
    rcases k with ⟨_ | _ | k, hk⟩
    · rfl
    · rfl
    · omega
  | .bin o a b => by
    simp [OpTree.toX, XTree.ty?, ty_toX t sigs a, ty_toX t sigs b]

theorem pw_toX (t : IntType) : ∀ a : OpTree, (a.toX t).pw = ([], a.wax)
  | .param _ => rfl
  | .bin o a b => by
    simp only [OpTree.toX, XTree.pw, pw_toX t a, pw_toX t b, OpTree.wax]
    rfl

theorem stmts_toX (t : IntType) (a : OpTree) : (a.toX t).stmts = [a.wax] := by
  simp [XTree.stmts, pw_toX t a]

theorem typesOk_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    xtypesOkL [("run", pwFn t ws e)] = true := by
  simp only [xtypesOkL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq]
  refine ⟨?_, ty_toX t _ e⟩
  rw [List.all_eq_true]
  intro w hw
  simp only [pwFn, List.mem_map] at hw
  obtain ⟨⟨k, a⟩, _, rfl⟩ := hw
  rcases k with ⟨_ | _ | k, hk⟩
  · simp [xsetOk, localTy?, pwFn, ty_toX]
  · simp [xsetOk, localTy?, pwFn, ty_toX]
  · omega

theorem stmts_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    (pwFn t ws e).toB.stmts = (pwStmts ws e).map fun s => (s.toB).wax t := by
  simp only [XFnL.toB, pwFn, pwStmts, List.map_append, List.map_map, List.map_cons,
    List.map_nil, stmts_toX]
  congr 1
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]
    simp [xsetStmts, pw_toX, GStmt.toB, BStmt.wax, setWax]

theorem ast_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    xtreesAstL [("run", pwFn t ws e)] =
      boundModuleAst t ((pwStmts ws e).map fun s => (s.toB).wax t) := by
  rw [← stmts_pw]
  rfl

theorem stmts_cons (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    ∃ s ss, pwStmts ws e = s :: ss := by
  cases ws with
  | nil => exact ⟨_, _, rfl⟩
  | cons w ws => exact ⟨_, _, rfl⟩

theorem decompile_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    Convert.decompile (pwMod t ws e) = .ok (xtreesAstL [("run", pwFn t ws e)]) :=
  decompile_xtreesModL _ (by simp) (by simp)
    (by intro p hp; simp at hp; subst hp; simp [pwFn]) (typesOk_pw t ws e)

/-- **The source prefix on the parameter-write subprofile.** Production decompile returns the
expected AST `A`, production `Render.render` prints it, and production `parseString` reads the
text back to a module equal to `A` up to locations. -/
theorem sourcePrefix_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    ∃ str p, Convert.decompile (pwMod t ws e) = .ok (xtreesAstL [("run", pwFn t ws e)]) ∧
      Render.render (xtreesAstL [("run", pwFn t ws e)]) = .ok str ∧
      parseString str = .ok p ∧ SameUpToLoc p (xtreesAstL [("run", pwFn t ws e)]) := by
  obtain ⟨s, ss, hs⟩ := stmts_cons ws e
  obtain ⟨str, p, hr, hp, hrel⟩ := parseString_render_gstmts t s ss
  refine ⟨str, p, decompile_pw t ws e, ?_, hp, ?_⟩
  · rw [ast_pw, hs]; exact hr
  · rw [ast_pw, hs]
    unfold SameUpToLoc
    rw [← relocModule_relocModule ⟨0, 0⟩ Loc.dummy p, hrel]

/-- The same through production's `RoundTrip.sourcePrefix` (decompile, render, `parseString`). -/
theorem roundTrip_sourcePrefix_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    ∃ p, RoundTrip.sourcePrefix (pwMod t ws e) = .ok p ∧
      SameUpToLoc p (xtreesAstL [("run", pwFn t ws e)]) := by
  obtain ⟨str, p, hd, hr, hp, hsame⟩ := sourcePrefix_pw t ws e
  refine ⟨p, ?_, hsame⟩
  simp only [RoundTrip.sourcePrefix, hd, hr, hp, Except.mapError, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreeSourceP
