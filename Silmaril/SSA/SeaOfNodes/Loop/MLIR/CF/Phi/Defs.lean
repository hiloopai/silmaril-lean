module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Defs
public import Silmaril.SSA.PhiView.Defs

/-! The two emitted header arrivals of the pure single-backedge CF loop. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi

open Silmaril.MLIR.Arith (Env Prim Var Width)
open Silmaril.MLIR.CF (Edge Frame Terminator)
open Silmaril.MLIR.Pure (Code Operands)

variable {Γ Δ carried : List Width} {result : Width}
variable {entrySigs headerSigs : List (List (Diamond.Ty Width))}

def terminal {Term : List Width → Type} : {scope : List Width} → Code TargetOp Term scope →
    (scope : List Width) × Term scope
  | _, .terminator term => ⟨_, term⟩
  | _, .letOp _ _ rest => terminal rest

def terminalEnv {Term : List Width → Type} : {scope : List Width} →
    (code : Code TargetOp Term scope) → Env scope → Env (terminal code).1
  | _, .terminator _, env => env
  | _, .letOp op args rest, env => terminalEnv rest (.cons (evalOp op (args.eval env)) env)

/-- The occurrence fixes both the predecessor and the successor slot. -/
def predecessor (g : Program Γ carried result entrySigs headerSigs) :
    (arrival : Incoming) → Code TargetOp (Terminator (Label carried result) [result])
      (arrival.select Γ (carried ++ Γ))
  | .entry => (lower g).entry
  | .backedge => (lower g).block .header

abbrev Scope (g : Program Γ carried result entrySigs headerSigs) (arrival : Incoming) :=
  (terminal (predecessor g arrival)).1

/-- The preheader uses its unconditional slot. The latch uses the true slot. -/
def successor (arrival : Incoming) :
    Terminator (Label carried result) [result] Δ → Option (Edge (Label carried result) Δ)
  | .br edge => arrival.select (some edge) none
  | .condBr _ yes _ => arrival.select none (some yes)
  | .ret _ => none

def headerArgs : Edge (Label carried result) Δ → Option (Operands Δ carried)
  | ⟨.header, args⟩ => some args
  | ⟨.exit, _⟩ => none

abbrev Types (widths : List Width) := widths.map Silmaril.Ty.base

def operand {w : Width} (v : Var Γ w) : PhiView.Operand (Types Γ) (.base w) :=
  ⟨v.index, by induction v with | here => rfl | there _ ih => exact ih⟩

def arguments : {widths : List Width} → Operands Γ widths → PhiView.Arguments (Types Γ) (Types widths)
  | _, .nil => fun i => (Nat.not_lt_zero _ i.isLt).elim
  | _, .cons v rest => fun i => Fin.cases (operand v) (arguments rest) i

def variableAt {w : Width} : {scope : List Width} → (index : Nat) →
    Isotope.LambdaSSA.At (Types scope) index (.base w) → Var scope w
  | [], index, typed => by cases index <;> cases typed
  | _ :: _, 0, typed => by
    have same : _ = w := Silmaril.Ty.base.inj (Option.some.inj typed)
    cases same
    exact .here
  | _ :: _, index + 1, typed => .there (variableAt index typed)

def operands : {widths : List Width} → PhiView.Arguments (Types Γ) (Types widths) → Operands Γ widths
  | [], _ => .nil
  | _ :: _, args =>
    let first := args ⟨0, Nat.zero_lt_succ _⟩
    .cons (variableAt first.val first.property) (operands fun i => args i.succ)

variable (g : Program Γ carried result entrySigs headerSigs)

def incoming (arrival : Incoming) : Option (Operands (Scope g arrival) carried) :=
  (successor arrival (terminal (predecessor g arrival)).2).bind headerArgs

structure Rows where
  operands : (arrival : Incoming) → Operands (Scope g arrival) carried
  checked : ∀ arrival, incoming g arrival = some (operands arrival)

/-- Read the actual emitted branch arguments in their predecessor scopes. -/
def readRows : Option (Rows g) :=
  if present : (incoming g .entry).isSome ∧ (incoming g .backedge).isSome then
    let found : (arrival : Incoming) → (incoming g arrival).isSome
      | .entry => present.1
      | .backedge => present.2
    some ⟨fun arrival => (incoming g arrival).get (found arrival),
      fun arrival => (Option.some_get (found arrival)).symm⟩
  else none

variable {g}

/-- Pack only the two selected leaves; label zero denotes the common header. -/
def Rows.terminators (rows : Rows g) (arrival : Incoming) : Isotope.LambdaSSA.Terminator Prim :=
  .br 0 (PhiView.packTerm (arguments (rows.operands arrival)))

def Rows.typing (rows : Rows g) : PhiView.SourceTyping (τ := Silmaril.Ty Width) rows.terminators where
  context arrival := Types (Scope g arrival)
  cases _ := .jump

def Rows.blockArgs (rows : Rows g) : PhiView.BlockArgs rows.typing (fun _ => Types carried)
  | ⟨arrival, .jump⟩ => ⟨arguments (rows.operands arrival), rfl⟩

def Rows.view (rows : Rows g) : PhiView.View rows.typing (fun _ => Types carried) :=
  PhiView.ofBlockArgs rows.blockArgs

def Rows.occurrence (rows : Rows g) (arrival : Incoming) : PhiView.EdgeOcc rows.terminators :=
  ⟨arrival, .jump⟩

/-- Decode the column at its original occurrence and restore its typed CF label. -/
def Rows.edge (rows : Rows g) (arrival : Incoming) : Edge (Label carried result) (Scope g arrival) :=
  ⟨.header, Phi.operands ((PhiView.toBlockArgs rows.view (rows.occurrence arrival)).val)⟩

def Rows.frame (rows : Rows g) (arrival : Incoming) (env : Env (arrival.select Γ (carried ++ Γ))) :
    Frame (Label carried result) :=
  (rows.edge arrival).eval (terminalEnv (predecessor g arrival) env)

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi
