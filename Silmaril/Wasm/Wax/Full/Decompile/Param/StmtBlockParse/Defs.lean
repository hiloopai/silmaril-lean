module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Defs

@[expose] public section

/-! # Statement runs with block instructions

`BlkSeq ts n i es bs j` says that, from cursor `i`, the token array holds a run of items that
production `stmtList` reads, at item fuel `n`, as `es`, ending at cursor `j`. Each item is one of:
* `stmt`: a `;`-terminated statement, read by `statement ts n` (as in `StmtSeq`);
* `block`: a block instruction (a `startsBlockInstr` token), read by `blockInstr ts n`, followed
  by a token that neither continues an expression (`continuesOnly`) nor is `;`. The next item
  starts right there, with no `;`.
* `blockSemi`: a block instruction followed by `;`. `stmtList` records the `;` as an empty item,
  which `processStmts` drops.

`bs` records which items are blocks followed by `;` (`true` for `blockSemi`). The run may be
empty. `StmtSeq` is the `stmt`-only case.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse

/-- A run of statements and block instructions, as production `stmtList` reads it. -/
inductive BlkSeq (ts : Array LToken) (n : Nat) :
    Nat → List (Instr Loc) → List Bool → Nat → Prop
  | nil (i : Nat) : BlkSeq ts n i [] [] i
  | stmt {i q j : Nat} {t : Token} {r r' : List Token} {e : Instr Loc} {es : List (Instr Loc)}
      {bs : List Bool} :
      (KL ts).drop i = t :: r → StmtHead t → i < q → frun (statement ts n) i = .ok (e, q) →
      (KL ts).drop q = .semi :: r' → BlkSeq ts n (q + 1) es bs j →
      BlkSeq ts n i (e :: es) (false :: bs) j
  | block {i q j : Nat} {t u : Token} {r r' : List Token} {e : Instr Loc}
      {es : List (Instr Loc)} {bs : List Bool} :
      (KL ts).drop i = t :: r → startsBlockInstr t = true → i < q →
      frun (blockInstr ts n) i = .ok (e, q) → (KL ts).drop q = u :: r' →
      continuesOnly u = false → u ≠ .semi → BlkSeq ts n q es bs j →
      BlkSeq ts n i (e :: es) (false :: bs) j
  | blockSemi {i q j : Nat} {t : Token} {r r' : List Token} {e : Instr Loc}
      {es : List (Instr Loc)} {bs : List Bool} :
      (KL ts).drop i = t :: r → startsBlockInstr t = true → i < q →
      frun (blockInstr ts n) i = .ok (e, q) → (KL ts).drop q = .semi :: r' →
      BlkSeq ts n (q + 1) es bs j → BlkSeq ts n i (e :: es) (true :: bs) j

end Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse
