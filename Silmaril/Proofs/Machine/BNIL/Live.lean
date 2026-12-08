module

public import Silmaril.Proofs.Machine.BNIL.Flow
public import Silmaril.Proofs.Machine.BNIL.Prepared
public import Silmaril.Proofs.Machine.BNIL.Validation
public import Silmaril.Proofs.Machine.BNIL.TraceBounds

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation
open Silmaril.Machine.BNIL VeIR.Plan

/-- Static facts extracted from admission to the translation. -/
structure Checked (c : Config) : Prop where
  valid : c.layout.valid = true
  small : c.size < 2^60
  calls : c.calls.length < 2^55
  program : c.p.validate = .ok ()
  sites : checkSites c = true

/-- A suspended caller remembers a non-entry program point. Its complete
    slice is below the next activation, even after several tail calls. -/
inductive Saved (c : Config) (i : Nat) (h : Heap) : Nat → ReturnTo → Stack → Prop where
  | outer {lo} : Saved c i h lo (.outer i) []
  | caller {lo : Nat} {a : Site} {f : Frame} {b : Block} {dst : Nat} {rest : Stack}
      (cov : Covered c a) (index : a.inv = i) (ready : Ready c a f b f.vars)
      (positive : 0 < f.index) (slot : dst < f.vars.size) (loc : Locals h a.base f.vars)
      (below : a.base + 2 * f.vars.size ≤ lo) (tail : Saved c i h a.base a.ret rest) :
      Saved c i h lo (.caller a.base dst (a.point f.pc f.index)) ((f, dst) :: rest)

structure Live (c : Config) (a : Site) (f : Frame) (b : Block)
    (vars : Array (Option UInt64)) (stack : Stack) (h : Heap) : Prop where
  cov : Covered c a
  ready : Ready c a f b vars
  loc : Locals h a.base vars
  saved : Saved c a.inv h a.base a.ret stack

/-- One source iteration can cross multiple LLVM blocks. A completed
    invocation has already stored its result and moved to the next label. -/
def Progress (c : Config) (i : Nat) (rets : List UInt64) (label : String) (h : Heap) :
    Except String SourceStep → Prop
  | .error e => e ≠ "instruction budget exhausted" ∧ Reaches c label h "trap" h
  | .ok (.done v s) => ∃ out, World c out s (rets ++ [v]) ∧
      Reaches c label h (invokeLabel (i+1)) out
  | .ok (.next f stack s) => ∃ a b vars out,
      a.inv = i ∧ Live c a f b vars stack out ∧ World c out s rets ∧
      Reaches c label h (a.point f.pc f.index) out

variable {c : Config} {h h' : Heap} {i lo high : Nat} {r : ReturnTo} {stack : Stack}

theorem Saved.move (saved : Saved c i h lo r stack) (grow : lo ≤ high)
    (same : ∀ j, c.output ≤ j → j < lo → h' j = h j) : Saved c i h' high r stack := by
  induction saved generalizing high with
  | outer => exact .outer
  | caller cov ix ready pos slot loc below tail ih =>
    exact .caller cov ix ready pos slot
      (loc.congr (fun j hj hj' => same j (Nat.le_trans cov.lo hj) (Nat.lt_of_lt_of_le hj' below)))
      (Nat.le_trans below grow) (ih (Nat.le_refl _) (fun j hj hj' => same j hj (by omega)))

end Silmaril.Proofs.Machine.BNIL.Simulation
