module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Defs

/-! # Close native SCF regions over their arm-local and parent values -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures

open Silmaril.MLIR
open Silmaril.MLIR.Arith (Width)
open Silmaril.MLIR.SCF.IfWhile (Arm LoopArm)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code Operands)

variable {O : Pure.OpSignature} {I J R Γ Δ C : List Width} {g : Scope Empty}

/-- The second layout holds the region entry values below any newer
locals. Each let-binding extends the first layout and weakens the second. -/
abbrev Finish (O : Pure.OpSignature) (T : List Width → Type) (F : List Width) (out : Row Empty) :=
  ∀ {Γ g}, T Γ → Layout g Γ → Layout g F → Code (Instr O) g out

def block {T : List Width → Type} {F : List Width} {out : Row Empty} (k : Finish O T F out) :
    {Γ : List Width} → Pure.Code O T Γ → {g : Scope Empty} →
      Layout g Γ → Layout g F → Code (Instr O) g out
  | _, .terminator t, _, ρ, saved => k t ρ saved
  | _, .letOp (w := w) op xs more, _, ρ, saved =>
    .prim (.call op) (Layout.pick ρ xs) (block k more (Layout.push ρ w) (Layout.older saved [w]))

def yieldBlock (c : Pure.Code O (SCF.Yield R) Γ) (ρ : Layout g Γ) : Code (Instr O) g (row R) :=
  block (fun (.yield xs) σ _ => .yield (Layout.pick σ xs)) c ρ ρ

abbrev scope (Γ C I : List Width) := (Γ ++ C) ++ I

/-- Replace only the argument prefix of a closure. -/
def replaceArgs (Γ C I : List Width) (old : Layout g (scope Γ C I)) (new : Layout g Δ) :
    Layout g (scope Δ C I) :=
  Layout.append (Layout.append new (Layout.suffix Γ (Layout.front (Γ ++ C) old)))
    (Layout.suffix (Γ ++ C) old)

abbrev payload (l : LoopArm O I J) := scope l.Payload l.Captures I

/-- Evaluate before and route the test followed by payload and captures.
The caller decides whether this is the initial test or a backedge. -/
def before {out : Row Empty} (l : LoopArm O I J)
    (k : ∀ {g}, Operands g (.control 2 :: row (payload l)) → Code (Instr O) g out)
    (ρ : Layout g (scope l.State l.Captures I)) : Code (Instr O) g out :=
  block (fun (.condition test xs) σ saved =>
    k (.cons (σ test) (Layout.all (replaceArgs l.State l.Captures I saved (Layout.select σ xs))))) l.before ρ ρ

/-- Feedback is post-tested. Start it only after an initial true test.
The carried values are the payload and the frozen lexical suffix. -/
def cycle (l : LoopArm O I J) : Code (Instr O) [row (payload l)] (.control 2 :: row (payload l)) :=
  let ρ : Layout _ (payload l) := Layout.first (payload l)
  block (fun (.yield xs) σ saved =>
    before l (fun ws => .yield ws) (replaceArgs l.Payload l.Captures I saved (Layout.select σ xs))) l.after ρ ρ

def branch (l : LoopArm O I J) (b : Fin 2) : Code (Instr O) [row (payload l)] (row (payload l)) :=
  let ws := Layout.all (Layout.first (payload l))
  if b = 0 then .yield ws
  else .feedback ws (cycle l) (.yield (Layout.all (Layout.last _ (payload l))))

def checkedLoop (l : LoopArm O I J) (ρ : Layout g (scope l.State l.Captures I)) : Code (Instr O) g (row J) :=
  before l (fun ws => .choose (extra := 0) ws (branch l) (yieldBlock l.tail (Layout.last _ (payload l)))) ρ

def arm : Arm O I J → Code (Instr O) [row I] (row J)
  | .straight c => yieldBlock c (Layout.first I)
  | .loop l =>
      block (fun t σ parent =>
        checkedLoop l (Layout.append (Layout.append (Layout.select σ t.init) (Layout.select σ t.captures)) parent))
        l.setup (Layout.first I) (Layout.first I)

/-- Closure conversion of the whole native program. The join sees the
chosen result and the original parent inputs, never an arm-local binder. -/
def close (p : SCF.IfWhile.Program O I R) : Code (Instr O) [row I] (row R) :=
  let ρ : Layout _ I := Layout.first I
  let joined : Layout _ (p.Joined ++ I) := Layout.append (Layout.last [row I] p.Joined) (Layout.older ρ p.Joined)
  .choose (extra := 0) (.cons (ρ p.test) (Layout.all ρ))
    (fun b => arm (if b = 0 then p.onFalse else p.onTrue))
    (block (fun (.ret xs) σ _ => .yield (Layout.pick σ xs)) p.cont joined joined)

def lower (p : SCF.IfWhile.Program O I R) : Program (Instr O) [row I] (row R) :=
  Loops.lower (close p)

end Silmaril.MLIRSSA.Ordered.Loops.Captures
