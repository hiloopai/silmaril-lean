module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Fuel.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Defs

/-!
# Named λRTL into operational λSSA with explicit register effects

The instruction state is the entire register file. Lexical λSSA binders carry
temporary values and block parameters. Only `read` and `write` access the
register file. Jumps, joins and branching are λSSA syntax.

An arbitrary `Option` model supplies the value algebra. Its values live in
λSSA atoms. We expose pairs and sums to λSSA only at destructors, so no
constructor/destructor laws are needed. Labels are resolved at compile time.
-/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.StatefulSSA

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Tm)

variable {V K F α : Type}

/-- Each instruction accesses one register or performs one model operation. -/
inductive Instr (V F : Type) where
  | read (x : V) | write (x : V)
  | unit | pair | inl | inr | unpair | split | app (f : F) | abort
  deriving Repr, DecidableEq

/-- The executable instruction interpreter. A malformed input or a failed
model operation has no result. -/
def runInstr [DecidableEq V] (m : Model F Option α) (i : Instr V F)
    (v : Value α) (σ : V → α) : Option (Value α × (V → α)) :=
  match i, v with
  | .read x, .unit => some (.atom (σ x), σ)
  | .write x, .atom a => some (.unit, upd σ x a)
  | .unit, .unit => some (.atom m.unit, σ)
  | .pair, .pair (.atom a) (.atom b) => some (.atom (m.pair a b), σ)
  | .inl, .atom a => some (.atom (m.inl a), σ)
  | .inr, .atom a => some (.atom (m.inr a), σ)
  | .unpair, .atom a => (m.unpair a).map fun p => (.pair (.atom p.1) (.atom p.2), σ)
  | .split, .atom a => (m.split a).map fun s =>
      (s.elim (fun b => .inl (.atom b)) (fun b => .inr (.atom b)), σ)
  | .app f, .atom a => (m.app f a).map fun b => (.atom b, σ)
  | .abort, .atom a => (m.abort a).map fun b => (.atom b, σ)
  | _, _ => none

/-- The graph of the executable interpreter in λSSA's instruction interface. -/
def step [DecidableEq V] (m : Model F Option α) (i : Instr V F)
    (v : Value α) (σ : V → α) (w : Value α) (τ : V → α) : Prop :=
  runInstr m i v σ = some (w, τ)

def value : Val V → Tm (Instr V F)
  | .var x => .op (.read x) .unit
  | .unit => .op .unit .unit
  | .pair a b => .op .pair (.pair (value a) (value b))

def operand : Op V F → Tm (Instr V F)
  | .val a => value a
  | .app f a => .op (.app f) (value a)
  | .inl a => .op .inl (value a)
  | .inr a => .op .inr (value a)
  | .abort a => .op .abort (value a)

abbrev Code (V F : Type) := Silmaril.Isotope.LambdaSSA.Region (Instr V F)

/-- Consume the incoming block or case parameter at index zero. -/
def assign (x : V) (body : Code V F) : Code V F :=
  .let₁ (.op (.write x) (.var 0)) body

/-- Translate a named region. In a pair assignment the second component
moves to index one after the first write. In a join the label is local
only in the entry, even if the handler jumps to a label of the same name. -/
def region [DecidableEq K] (exit : K → Nat) : Region V K F → Code V F
  | .br k a => .br (exit k) (value a)
  | .let1 x o r => .let₁ (.op (.write x) (operand o)) (region exit r)
  | .let2 x y o r => .let₂ (.op .unpair (operand o))
      (.let₁ (.op (.write x) (.var 1)) (.let₁ (.op (.write y) (.var 1)) (region exit r)))
  | .case o x r y s => .case (.op .split (operand o))
      (assign x (region exit r)) (assign y (region exit s))
  | .join r k x t => .cfg (region (fun j => if j = k then 0 else exit j + 1) r) 1
      (fun _ => assign x (region (fun j => exit j + 1) t))

/-- Local indices take precedence over external exits. Like cyclic λRTL,
this resolves duplicate keys to the first block. -/
def resolve [DecidableEq K] (exit : K → Nat) (k : K) : List (K × CFG.Block V K F) → Nat
  | [] => exit k
  | (j, _) :: rest => if k = j then 0 else resolve exit k rest + 1

def blocks [DecidableEq K] (exit : K → Nat) (bs : List (K × CFG.Block V K F))
    (i : Fin bs.length) : Code V F :=
  let b := bs[i].2
  assign b.param (region (fun k => resolve exit k bs) b.body.toRegion)

/-- One mutually recursive λSSA CFG, independent of the execution budget. -/
def graph [DecidableEq K] (exit : K → Nat) (g : CFG V K F) : Code V F :=
  .cfg (region (fun k => resolve exit k g.blocks) g.entry.toRegion)
    g.blocks.length (blocks exit g.blocks)

end Silmaril.SSA.LambdaRTL.StatefulSSA
