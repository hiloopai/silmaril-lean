module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Defs

/-! Execute the admitted single-backedge loop with occurrence-indexed Φ reads. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Frame)

variable {Γ carried : List Width} {result : Width}
variable {entrySigs headerSigs : List (List (Diamond.Ty Width))}
variable {g : Program Γ carried result entrySigs headerSigs}

/-- Read the entire column in the same predecessor environment. -/
def evalColumn (env : Env Γ) :
    {widths : List Width} → PhiView.Arguments (Types Γ) (Types widths) → Env widths
  | [], _ => .nil
  | _ :: _, column =>
    let first := column ⟨0, Nat.zero_lt_succ _⟩
    .cons (env.get (variableAt first.val first.property)) (evalColumn env fun i => column i.succ)

def Rows.readColumn (rows : Rows g) (arrival : Incoming) (env : Env (Scope g arrival)) : Env carried :=
  evalColumn env (rows.view.table.column (rows.occurrence arrival))

/-- Run the emitted preheader producers, then bind the entry column. -/
def Rows.enter (rows : Rows g) (input : Env Γ) : Frame (Label carried result) :=
  ⟨.header, rows.readColumn .entry (terminalEnv (predecessor g .entry) input)⟩

/-- Run header producers and test the emitted guard. The true slot reads
the feedback column. The false slot uses the original exit edge. -/
def Rows.headerStep? (rows : Rows g) (input : Env Γ) (old : Env carried) :
    Option (Frame (Label carried result)) :=
  let code := predecessor g .backedge
  let env := terminalEnv code (old.append input)
  match (terminal code).2 with
  | .condBr test _ exit =>
    some (if (env.get test).getLsbD 0 then ⟨.header, rows.readColumn .backedge env⟩ else exit.eval env)
  | _ => none

/-- Continue from a typed frame with one fuel unit per emitted block. -/
def Rows.runFrom (rows : Rows g) (input : Env Γ) :
    Nat → Frame (Label carried result) → Option (Env [result])
  | 0, _ => none
  | fuel + 1, ⟨.header, old⟩ => (rows.headerStep? input old).bind (rows.runFrom input fuel)
  | _ + 1, ⟨.exit, out⟩ => some out

/-- Execute the preheader and follow the selected Φ columns up to raw CF block fuel. -/
def Rows.run (rows : Rows g) (input : Env Γ) : Nat → Option (Env [result])
  | 0 => none
  | fuel + 1 => rows.runFrom input fuel (rows.enter input)

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi
