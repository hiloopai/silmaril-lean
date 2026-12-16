module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Defs

/-! # Interpret nested regions directly in lexical environments -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive

open Silmaril.MLIR
open _root_.SSA (Tree)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {Γ A J S P C R : Ctx} {w : Arith.Width} {k : Kind}

abbrev Flow (X : Type) := Computation M (Error M ⊕ X)

abbrev Run (Γ : Ctx) (k : Kind) := Point M Γ → Flow M (k.Value × M.State)

def extend (x : Arith.Env Γ) (z : Arith.Env C) (v : Point M A) : Point M (scope A C Γ) :=
  ((v.1.append z).append x, v.2)

noncomputable section

def chain {X Y : Type} (a : Flow M X) (f : X → Flow M Y) : Flow M Y :=
  Tree.bind a (Sum.elim (fun e => Tree.ret (.inl e)) f)

def finish (k : Kind) (t : k.Term Γ) : Run M Γ k :=
  fun (x, s) => Tree.ret (.inr (k.read t x, s))

def call (op : O A w) (xs : Pure.Operands Γ A) (next : Run M (w :: Γ) k) : Run M Γ k :=
  fun (x, s) => Tree.node (request M op (xs.eval x) s)
    (Sum.elim (fun e => Tree.ret (.inl e)) (fun v => next (.cons (word M v.1) x, v.2)))

def choose (t : Arith.Var Γ Pure.i1) (yes no : Run M Γ (.yield J))
    (next : Run M (J ++ Γ) k) : Run M Γ k :=
  fun (x, s) => chain M ((if (x.get t).getLsbD 0 then yes else no) (x, s))
    (fun v => next (v.1.append x, v.2))

/-- One backedge starts after a true test. Either region may itself
fail, block or iterate. A false test exits with the new payload. -/
def step (test : Run M S (.condition P)) (body : Run M P (.yield S))
    (v : Point M P) : Computation M (Exit M P ⊕ Point M P) :=
  Tree.bind (chain M (body v) test) (Sum.elim (fun e => Tree.ret (.inl (.inl e))) fun ((b, y), s) =>
    Tree.ret (if b then .inr (y, s) else .inl (.inr (y, s))))

/-- The initial test can exit without executing the body at all. -/
def iterate (test : Run M S (.condition P)) (body : Run M P (.yield S)) : Run M S (.yield P) :=
  fun v => chain M (test v) (fun ((b, y), s) =>
    if b then Tree.dagger (step M test body) (y, s) else Tree.ret (.inr (y, s)))

def loop (setup : Run M Γ (.enter S C)) (before : Run M (scope S C Γ) (.condition P))
    (after : Run M (scope P C Γ) (.yield S)) (next : Run M (scope P C Γ) k) : Run M Γ k :=
  fun (x, s) => chain M (setup (x, s)) fun ((v, z), u) =>
    chain M (iterate M (before ∘ extend M x z) (after ∘ extend M x z) (v, u)) (next ∘ extend M x z)

def eval : {Γ : Ctx} → {k : Kind} → Block O Γ k → Run M Γ k
  | _, k, .done t => finish M k t
  | _, _, .letOp op xs next => call M op xs (eval next)
  | _, _, .letIf t yes no next => choose M t (eval yes) (eval no) (eval next)
  | _, _, .letWhile setup before after next => loop M (eval setup) (eval before) (eval after) (eval next)

def publish (p : Point M R) : Traces.Behavior M (row R) :=
  Tree.ret (.inr (pack M p.1, p.2))

/-- Expose the same event and result types as the grouped machine. -/
def behavior (c : Block O Γ (.yield R)) (x : Arith.Env Γ) (s : M.State) : Traces.Behavior M (row R) :=
  chain M (eval M c (x, s)) (publish M)

end
end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive
