module

public import Silmaril.Computability.Pds.Pack.Defs
public import Silmaril.Computability.Pds.Store.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# The packer, handed to the prepared query machine

[The packer](../Pack/Defs.lean) ends at the handoff `hand` with `Store.queryFrame` on its `frame`
record stack and every other stack empty. [The prepared query machine](../Store/Defs.lean),
`Store.wProgram`, starts from `queryFrame` on its own `cand` stack. This module joins them
into one `Turing.TM2` program. Neither machine is edited.

## The joined machine

`solveProgram F hand` is generic in the **front** machine `F`. That is any machine over the
packer's stacks `Pack.PStk` and state `Grammar.St` with a handoff label `hand`: the packer itself
(`F = packProgram`), or the validator followed by the packer (the preflight, in the composed
solver). It has

* **stacks** `PStk ⊕ WStk`, with the packer's alphabets on the left and `WSym` on the right. The
  packer's `frame` stack and `wProgram`'s `cand` stack are **shared**: every front statement
  that touches `frame` touches `.inr .cand` instead (`frontStmt`), and the left slot `frame`
  stays empty forever. Nothing is copied at the handoff.
* **state** `St × WSt`. The front reads and writes the first component and `wProgram` the
  second.
* **labels** `Λf ⊕ Option WLbl`: the front's, `wProgram`'s, and one more, `none`, which reads
  the answer.

`frontStmt` lifts each front statement, and `backStmt` lifts each `wProgram` statement. A
`wProgram` **halt becomes a jump to `none`**. There `readStmt` pops the answer token
`wProgram` left on its key stack into the first state component, `accept` for `bitSym true` and
`reject` otherwise, and halts. The front's `hand` is retargeted to `wProgram`'s entry `.fg0`.
Every other front label and every `wProgram` label runs its lifted statement.

**Overhead.** Exactly two transitions: the jump at `hand` and the read at `none`.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.PackSolver

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Pack
open Silmaril.Computability.Pds.Store
open Silmaril.Computability.Pds.Wire
open Turing

/-! ## Stacks, alphabets, labels, state -/

/-- The joined machine's stacks: the packer's and `wProgram`'s. -/
abbrev OStk := PStk ⊕ WStk

/-- The packer's alphabets on the left, `WSym` on the right. -/
abbrev oalph : OStk → Type
  | .inl k => palph k
  | .inr _ => WSym

/-- The joined state. -/
abbrev OSt := St × WSt

/-- The joined labels: the front's, `wProgram`'s (`some`), and the answer read (`none`). -/
abbrev OLbl (Λf : Type) := Λf ⊕ Option WLbl

variable {Λf : Type}

/-! ## The front, lifted: `frame` is `cand` -/

/-- Push onto a packer stack, with `frame` redirected to `wProgram`'s `cand`. -/
def pushF : (k : PStk) → (OSt → palph k) → TM2.Stmt oalph (OLbl Λf) OSt →
    TM2.Stmt oalph (OLbl Λf) OSt
  | .inl s => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inl (Sum.inl s) : OStk) f q
  | .inr .decl => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inl (Sum.inr .decl) : OStk) f q
  | .inr .letr => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inl (Sum.inr .letr) : OStk) f q
  | .inr .rule => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inl (Sum.inr .rule) : OStk) f q
  | .inr .tmp => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inl (Sum.inr .tmp) : OStk) f q
  | .inr .acc => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inl (Sum.inr .acc) : OStk) f q
  | .inr .edge => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inl (Sum.inr .edge) : OStk) f q
  | .inr .fin => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inl (Sum.inr .fin) : OStk) f q
  | .inr .root => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inl (Sum.inr .root) : OStk) f q
  | .inr .word => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inl (Sum.inr .word) : OStk) f q
  | .inr .nacc => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inl (Sum.inr .nacc) : OStk) f q
  | .inr .nscan => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inl (Sum.inr .nscan) : OStk) f q
  | .inr .ntgt => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inl (Sum.inr .ntgt) : OStk) f q
  | .inr .nfwd => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inl (Sum.inr .nfwd) : OStk) f q
  | .inr .nedge => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inl (Sum.inr .nedge) : OStk) f q
  | .inr .frame => fun f q => TM2.Stmt.push (Γ := oalph) (Sum.inr .cand : OStk) f q

/-- Peek at a packer stack, with `frame` redirected. -/
def peekF : (k : PStk) → (OSt → Option (palph k) → OSt) → TM2.Stmt oalph (OLbl Λf) OSt →
    TM2.Stmt oalph (OLbl Λf) OSt
  | .inl s => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inl (Sum.inl s) : OStk) f q
  | .inr .decl => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inl (Sum.inr .decl) : OStk) f q
  | .inr .letr => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inl (Sum.inr .letr) : OStk) f q
  | .inr .rule => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inl (Sum.inr .rule) : OStk) f q
  | .inr .tmp => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inl (Sum.inr .tmp) : OStk) f q
  | .inr .acc => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inl (Sum.inr .acc) : OStk) f q
  | .inr .edge => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inl (Sum.inr .edge) : OStk) f q
  | .inr .fin => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inl (Sum.inr .fin) : OStk) f q
  | .inr .root => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inl (Sum.inr .root) : OStk) f q
  | .inr .word => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inl (Sum.inr .word) : OStk) f q
  | .inr .nacc => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inl (Sum.inr .nacc) : OStk) f q
  | .inr .nscan => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inl (Sum.inr .nscan) : OStk) f q
  | .inr .ntgt => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inl (Sum.inr .ntgt) : OStk) f q
  | .inr .nfwd => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inl (Sum.inr .nfwd) : OStk) f q
  | .inr .nedge => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inl (Sum.inr .nedge) : OStk) f q
  | .inr .frame => fun f q => TM2.Stmt.peek (Γ := oalph) (Sum.inr .cand : OStk) f q

/-- Pop a packer stack, with `frame` redirected. -/
def popF : (k : PStk) → (OSt → Option (palph k) → OSt) → TM2.Stmt oalph (OLbl Λf) OSt →
    TM2.Stmt oalph (OLbl Λf) OSt
  | .inl s => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inl (Sum.inl s) : OStk) f q
  | .inr .decl => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inl (Sum.inr .decl) : OStk) f q
  | .inr .letr => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inl (Sum.inr .letr) : OStk) f q
  | .inr .rule => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inl (Sum.inr .rule) : OStk) f q
  | .inr .tmp => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inl (Sum.inr .tmp) : OStk) f q
  | .inr .acc => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inl (Sum.inr .acc) : OStk) f q
  | .inr .edge => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inl (Sum.inr .edge) : OStk) f q
  | .inr .fin => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inl (Sum.inr .fin) : OStk) f q
  | .inr .root => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inl (Sum.inr .root) : OStk) f q
  | .inr .word => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inl (Sum.inr .word) : OStk) f q
  | .inr .nacc => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inl (Sum.inr .nacc) : OStk) f q
  | .inr .nscan => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inl (Sum.inr .nscan) : OStk) f q
  | .inr .ntgt => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inl (Sum.inr .ntgt) : OStk) f q
  | .inr .nfwd => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inl (Sum.inr .nfwd) : OStk) f q
  | .inr .nedge => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inl (Sum.inr .nedge) : OStk) f q
  | .inr .frame => fun f q => TM2.Stmt.pop (Γ := oalph) (Sum.inr .cand : OStk) f q

/-- **A front statement in the joined machine**: the same actions on the packer's stacks
(`frame` shared with `cand`) and the first state component, its jumps on the left. -/
def frontStmt : TM2.Stmt palph Λf St → TM2.Stmt oalph (OLbl Λf) OSt
  | .push k f q => pushF k (fun v => f v.1) (frontStmt q)
  | .peek k f q => peekF k (fun v x => (f v.1 x, v.2)) (frontStmt q)
  | .pop k f q => popF k (fun v x => (f v.1 x, v.2)) (frontStmt q)
  | .load a q => .load (fun v => (a v.1, v.2)) (frontStmt q)
  | .branch p q₁ q₂ => .branch (fun v => p v.1) (frontStmt q₁) (frontStmt q₂)
  | .goto l => .goto fun v => .inl (l v.1)
  | .halt => .halt

/-- **A `wProgram` statement in the joined machine**: its actions on the right stacks and the
second state component, its jumps on `some`, and its halt a jump to the answer read. -/
def backStmt : TM2.Stmt wAlph WLbl WSt → TM2.Stmt oalph (OLbl Λf) OSt
  | .push k f q => .push (.inr k) (fun v => f v.2) (backStmt q)
  | .peek k f q => .peek (.inr k) (fun v x => (v.1, f v.2 x)) (backStmt q)
  | .pop k f q => .pop (.inr k) (fun v x => (v.1, f v.2 x)) (backStmt q)
  | .load a q => .load (fun v => (v.1, a v.2)) (backStmt q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2) (backStmt q₁) (backStmt q₂)
  | .goto l => .goto fun v => .inr (some (l v.2))
  | .halt => .goto fun _ => .inr none

/-- **The answer read**: `wProgram`'s answer token, off its key stack, into the first state
component — `accept` for `bitSym true`, `reject` otherwise — then halt. -/
def readStmt : TM2.Stmt oalph (OLbl Λf) OSt :=
  .pop (.inr .key) (fun v x => (if x = some (bitSym true) then .accept else .reject, v.2)) .halt

/-- **The joined program.** The front's statements, except that its handoff jumps to
`wProgram`'s entry; `wProgram`'s statements; and the answer read. -/
def solveProgram [DecidableEq Λf] (F : Λf → TM2.Stmt palph Λf St) (hand : Λf) :
    OLbl Λf → TM2.Stmt oalph (OLbl Λf) OSt
  | .inl l => if l = hand then .goto (fun _ => .inr (some .fg0)) else frontStmt (F l)
  | .inr (some l) => backStmt (wProgram l)
  | .inr none => readStmt

/-! ## Configurations -/

/-- The joined stacks during the front: the packer's stacks, `frame` on `cand`, and the other
`wProgram` stacks `W`. -/
def frontStk (S : ∀ k : PStk, List (palph k)) (W : WStk → List WSym) :
    ∀ k : OStk, List (oalph k)
  | .inl (.inr .frame) => []
  | .inl k => S k
  | .inr .cand => S (.inr .frame)
  | .inr x => W x

/-- A front configuration in the joined machine. -/
def frontCfg (c : TM2.Cfg palph Λf St) (w : WSt) (W : WStk → List WSym) :
    TM2.Cfg oalph (OLbl Λf) OSt :=
  ⟨c.l.map .inl, (c.var, w), frontStk c.stk W⟩

/-- The joined stacks during `wProgram`: the packer's stacks `P` and `wProgram`'s. -/
def backStk (P : ∀ k : PStk, List (palph k)) (S : WStk → List WSym) :
    ∀ k : OStk, List (oalph k)
  | .inl k => P k
  | .inr x => S x

/-- A `wProgram` configuration in the joined machine: running at `some l`, and halted at the
answer read. -/
def backCfg (c : TM2.Cfg wAlph WLbl WSt) (st : St) (P : ∀ k : PStk, List (palph k)) :
    TM2.Cfg oalph (OLbl Λf) OSt :=
  ⟨some (.inr c.l), (st, c.var), backStk P c.stk⟩

/-- The packer's stacks, all empty. -/
def emptyP : ∀ k : PStk, List (palph k) := extStk (stks [] [] noCtr) noRec

/-- The answer the joined machine halts with. -/
def answerOf (v : OSt) : Bool := v.1 == .accept

/-! ## The PackSolver: the packer, then `wProgram` -/

/-- **The packer, then the prepared query machine.** -/
def packSolve : OLbl PLbl → TM2.Stmt oalph (OLbl PLbl) OSt := solveProgram packProgram .hand

end Silmaril.Computability.Pds.PackSolver

end
