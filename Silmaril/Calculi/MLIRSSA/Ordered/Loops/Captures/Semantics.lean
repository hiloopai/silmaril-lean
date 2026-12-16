module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Defs

/-!
# Ordered observations directly on native SCF

The original evaluator is pure. This extension exposes its bindings
as requests, retaining lexical environments across the loop. No
grouped program or compiler is consulted.
-/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures

open Silmaril.MLIR
open Silmaril.MLIR.Arith (Width)
open Silmaril.MLIR.SCF.IfWhile (Arm LoopArm)
open _root_.SSA (Tree)
open Traces (Request Reply Behavior)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {Γ I J R : List Width} {w : Width}

def request (op : O Γ w) (xs : Arith.Env Γ) (s : M.State) : Request M :=
  ⟨⟨_, _, .call op⟩, (pack M xs, s)⟩

def word (v : Data M (row [w])) : BitVec w.val := BitVec.ofFin (v.get .head).down

abbrev Error := M.Fault × M.State
abbrev Point (Γ : List Width) := Arith.Env Γ × M.State
abbrev Exit (Γ : List Width) := Error M ⊕ Point M Γ
abbrev Computation (X : Type) := Tree (Reply M) X
abbrev End (T : List Width → Type) (X : Type) :=
  ∀ {Γ}, T Γ → Arith.Env Γ → M.State → Computation M X

noncomputable section

/-- Interpret each let-bound operation once. The native terminator
sees the resulting environment with the newest SSA value first. -/
def eval {T : List Width → Type} {X : Type} (k : End M T X) (fail : Error M → Computation M X) :
    {Γ : List Width} → Pure.Code O T Γ → Arith.Env Γ → M.State → Computation M X
  | _, .terminator t, x, s => k t x s
  | _, .letOp op args rest, x, s =>
      Tree.node (request M op (args.eval x) s)
        (Sum.elim fail fun p => eval k fail rest (.cons (word M p.1) x) p.2)

def evaluateYield (c : Pure.Code O (SCF.Yield R) Γ) (x : Arith.Env Γ) (s : M.State) : Behavior M (row R) :=
  eval M (fun t y u => Tree.ret (.inr (pack M (t.eval y), u))) (fun e => Tree.ret (.inl e)) c x s

variable (l : LoopArm O I J) (x : Arith.Env I) (saved : Arith.Env l.Captures)

def check {X : Type} (k : Bool → Point M l.Payload → Computation M X)
    (fail : Error M → Computation M X) (v : Point M l.State) : Computation M X :=
  eval M (fun t y s => let (b, z) := t.eval y; k b (z, s)) fail l.before ((v.1.append saved).append x) v.2

/-- Start just after a true test. Yield a fresh state, then compute
the next test. Neither region can overwrite a lexical capture. -/
def repeatStep (v : Point M l.Payload) : Computation M (Exit M l.Payload ⊕ Point M l.Payload) :=
  let fail := fun e => Tree.ret (.inl (.inl e))
  eval M (fun t y s => check M l x saved
    (fun b p => Tree.ret (if b then .inr p else .inl (.inr p))) fail (t.eval y, s))
    fail l.after ((v.1.append saved).append x) v.2

/-- Test before the first iteration. A false test goes directly to
the arm tail with the condition payload. -/
def loopTree (v : Point M l.State) : Behavior M (row J) :=
  let fail := fun e => Tree.ret (.inl e)
  let tail := fun p : Point M l.Payload => evaluateYield M l.tail ((p.1.append saved).append x) p.2
  check M l x saved (fun b p =>
    if b then Tree.bind (Tree.dagger (repeatStep M l x saved) p) (Sum.elim fail tail)
    else tail p) fail v

def armTree (a : Arm O I J) (env : Arith.Env I) (s : M.State) : Behavior M (row J) :=
  match a with
  | .straight c => evaluateYield M c env s
  | .loop body => eval M (fun t y u =>
      let (v, c) := t.eval y
      loopTree M body env c (v, u)) (fun e => Tree.ret (.inl e)) body.setup env s

/-- Control and variable lookup follow the original native syntax.
Outputs and events use the ordered compiler's public packet layout. -/
def native (p : SCF.IfWhile.Program O I R) (env : Arith.Env I) (s : M.State) : Behavior M (row R) :=
  let a := if (env.get p.test).getLsbD 0 then p.onTrue else p.onFalse
  Tree.bind (armTree M a env s) (Traces.resume M fun v =>
    eval M (fun t y u => Tree.ret (.inr (pack M (t.eval y), u))) (fun e => Tree.ret (.inl e))
      p.cont ((unpack M p.Joined v.1).append env) v.2)

end
end Silmaril.MLIRSSA.Ordered.Loops.Captures
