module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBStmtText
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBStmtParse

@[expose] public section

/-! # Proofs: every generated statement satisfies the statement contract -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip

theorem kinds_g (t : IntType) (s : GStmt) :
    (gStmt t s).kinds = Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.lexK t s := by
  simp [gStmt, Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.toB_kinds]

theorem stmts_g (t : IntType) (s : GStmt) :
    Render.stmts 1 [(gStmt t s).wax] =
      .ok ("    " ++ String.ofList (gStmt t s).text ++ ";\n") := by
  simp only [gStmt, Render.stmts,
    Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.render_gstmt 1 t s,
    Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.gstmt_startsWithBlock t s, bind, Except.bind,
    pure, Except.pure, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
  apply String.ext
  simp [Render.indent, String.toList_append]

theorem stmtCursor_g (t : IntType) (s : GStmt) : StmtCursor (gStmt t s) := by
  intro ts n j k r es bs hn h htail
  have hk := Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.toB_kinds t s
  rw [kinds_g] at h htail
  have h' : (KL ts).drop j = (s.toB).kinds t ++ r := by rw [h, hk]; simp
  obtain ⟨tok, r0, e, q, hd, hh, hiq, hst, hq, hql, hw⟩ :=
    Proofs.Wasm.Wax.Full.Decompile.Param.BStmtParse.frun_bstmt (t := t) s.toB r h' hn
  have htail' : StmtBlockParse.BlkSeq ts n (q + 1) es bs k := by
    rw [hql, hk, List.length_append, List.length_singleton, ← Nat.add_assoc]; exact htail
  exact ⟨e, false, StmtBlockParse.BlkSeq.stmt hd hh hiq hst hq htail', hw⟩

/-- **Every generated statement** satisfies the statement contract. -/
theorem stmtRT_g (t : IntType) (s : GStmt) : StmtRT (gStmt t s) := by
  refine ⟨stmts_g t s, ?_, ?_, stmtCursor_g t s⟩
  · have := Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.stmtLex_g t s
    rw [show (gStmt t s).lex = Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.lexStmt t s by
      simp [BodyStmt.lex, Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.lexStmt, kinds_g]; rfl]
    exact this
  · have hf := Proofs.Wasm.Wax.Full.Decompile.Param.BStmtParse.fuel_le t s.toB
    have hk := Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.toB_kinds t s
    have hl : (gStmt t s).kinds.length + 1 = ((s.toB).kinds t).length := by
      rw [kinds_g, hk]; simp
    simp only [gStmt] at hl ⊢
    omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip
