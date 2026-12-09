module

public import Silmaril.Languages.Rust.Grammar.LocalBlock.Defs
import all Silmaril.Languages.Rust.Grammar.Parser

namespace Silmaril.Languages.Rust.Grammar.Parser

/-- The only cursor information erased by the entry adapter that matters to
ordinary recursion. Check the cursor of a successful `let`, or the expression
cursor before a written semicolon. Empty, explicit semicolon and extern steps
never need this witness. No ordinary contents parse occurs in the predicate. -/
public def LegacyReplayFrame (fuel eof : Nat) (trees : List TokenTree) : Prop :=
  let input : Cursor := ⟨trees, eof⟩
  if input.trees.isEmpty || (punct ';' input).isSome then True
  else match word "let" input with
    | some (start, after) =>
      ∀ stmt next, initializedLet (parseExpr fuel .expr) fuel start after = .ok (stmt, next) → next.eofByte = eof
    | none =>
      ∀ expr next, localExternStmtPrefix (fuel + 1) eof trees = .ok none →
        parseExpr fuel .statement input = .ok (expr, next) →
        (punct ';' next).isSome → next.eofByte = eof

/-- A proof-facing name for the existing ordinary contents reader. There is
no new parse loop or runtime caller. -/
public def ordinaryContentsReplay (fuel eof : Nat) (trees : List TokenTree) :
    Except Diagnostic (List Stmt × Option Expr) :=
  parseBlockContents fuel ⟨trees, eof⟩

private theorem punct_eof {c next : Cursor} {ch : Char} {s : Span}
    (h : punct ch c = some (s, next)) : next.eofByte = c.eofByte := by
  unfold punct at h
  split at h <;> try contradiction
  split at h <;> cases h <;> rfl

private theorem cursor_eq {c : Cursor} {eof : Nat} (h : c.eofByte = eof) : c = ⟨c.trees, eof⟩ := by
  cases c; cases h; rfl

private theorem replay_step {fuel eof : Nat} {trees : List TokenTree} (frame : LegacyReplayFrame fuel eof trees) :
    ordinaryContentsReplay (fuel + 1) eof trees = (do
      match ← legacyBlockEntryPrefix fuel eof trees with
      | .inl tail => return ([], tail)
      | .inr (stmt, rest) =>
        let (stmts, tail) ← ordinaryContentsReplay fuel eof rest
        return (stmt :: stmts, tail)) := by
  simp only [ordinaryContentsReplay, parseBlockContents, legacyBlockEntryPrefix,
    bind, Except.bind, pure, Except.pure]
  unfold LegacyReplayFrame at frame
  by_cases he : trees.isEmpty = true
  · simp [he]
  have he' : trees.isEmpty = false := Bool.eq_false_iff.mpr he
  cases hp : punct ';' ⟨trees, eof⟩ with
  | some p =>
    rcases p with ⟨span, next⟩
    simp [he']
    have h : next.eofByte = eof := punct_eof hp
    rw [← cursor_eq h]
  | none =>
    cases hl : word "let" ⟨trees, eof⟩ with
    | some p =>
      rcases p with ⟨start, after⟩
      simp [he', hp, hl] at frame
      cases hs : initializedLet (parseExpr fuel .expr) fuel start after with
      | error => simp [he', hs]
      | ok v =>
        rcases v with ⟨stmt, next⟩
        simp [he', hs]
        rw [← cursor_eq (frame stmt next hs)]
    | none =>
      simp [he', hp, hl] at frame
      cases hx : localExternStmtPrefix (fuel + 1) eof trees with
      | error => simp [he']
      | ok opt =>
        cases opt with
        | some p => rcases p with ⟨stmt, rest⟩; simp [he']
        | none =>
          cases hr : parseExpr fuel .statement ⟨trees, eof⟩ with
          | error => simp [he']
          | ok p =>
            rcases p with ⟨expr, next⟩
            by_cases hn : next.trees.isEmpty
            · simp [he', hn]
            · cases ht : punct ';' next with
              | none => simp [he', hn, require, ht]
              | some v =>
                rcases v with ⟨semi, rest⟩
                simp [he', hn, require, ht]
                have hf := frame expr.val expr.property next hx hr (by simp [ht])
                rw [← cursor_eq ((punct_eof ht).trans hf)]

public theorem replay_statement {fuel eof : Nat} {trees rest : List TokenTree} {stmt : Stmt}
    {stmts : List Stmt} {tail : Option Expr} (frame : LegacyReplayFrame fuel eof trees)
    (step : LocalEntrySyntax fuel eof trees (.inr (.legacy stmt, rest))) :
    ordinaryContentsReplay (fuel + 1) eof trees = .ok (stmt :: stmts, tail) ↔
      ordinaryContentsReplay fuel eof rest = .ok (stmts, tail) := by
  cases step with
  | legacy _ read =>
    rw [replay_step frame, read]
    cases h : ordinaryContentsReplay fuel eof rest with
    | error => simp [h, bind, Except.bind]
    | ok pair => rcases pair with ⟨items, value⟩; simp [h, bind, Except.bind, pure, Except.pure]

public theorem replay_tail {fuel eof : Nat} {trees : List TokenTree} {tail : Option Expr}
    (frame : LegacyReplayFrame fuel eof trees) (step : LocalEntrySyntax fuel eof trees (.inl tail)) :
    ordinaryContentsReplay (fuel + 1) eof trees = .ok ([], tail) := by
  cases step with
  | tail _ read => rw [replay_step frame, read]; rfl

end Silmaril.Languages.Rust.Grammar.Parser
