module

public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar

@[expose] public section

/-! # Statement-list cursors

Production `Parse.stmtList` reads a block's statements up to (not including) its closing `}`.
`StmtSeq ts n i es j` says that, from cursor `i`, the token array `ts` holds a run of
`;`-terminated statements. Production `Parse.statement ts n` reads each one, and they parse to
`es`. The run ends at cursor `j`.

Each statement starts with a `StmtHead`: a token that production `stmtList` sends to `statement`.
That rules out `;`, `#` (hints and `#[if]` groups) and the block-instruction keywords, which
`stmtList` dispatches separately. The run may be empty.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- A first token that production `stmtList` hands to `statement`. -/
def StmtHead (t : Token) : Prop :=
  t ≠ .semi ∧ t ≠ .sharp ∧ startsBlockInstr t = false ∧
    (startsExpr t || t == .nop || t == .unreachable || t == .let_ || t == .br ||
      t == .brTable || t == .return_ || t == .throw || t == .throwRef || t == .become) = true

/-- A run of `;`-terminated statements from `i`, parsed to `es`, ending at `j`. -/
def StmtSeq (ts : Array LToken) (n : Nat) : Nat → List (Instr Loc) → Nat → Prop
  | i, [], j => j = i
  | i, e :: es, j => ∃ t r q, (KL ts).drop i = t :: r ∧ StmtHead t ∧ i < q ∧
      frun (statement ts n) i = .ok (e, q) ∧ (∃ r', (KL ts).drop q = .semi :: r') ∧
      StmtSeq ts n (q + 1) es j

/-- The literal and parenthesized expression heads that production `statement` passes straight
to `plainStatement`. -/
def LitHead (t : Token) : Prop :=
  t = .minus ∨ t = .lparen ∨ t = .inf ∨ t = .nan ∨ (∃ x, t = .int x) ∨ (∃ x, t = .float x)

end Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse
