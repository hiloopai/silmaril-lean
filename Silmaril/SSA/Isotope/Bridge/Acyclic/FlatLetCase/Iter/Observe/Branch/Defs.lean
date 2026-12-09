module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Capture.Defs

/-! # Silent rows that branch on read-only captures

**Open code** (`fwdTree d f`). A silent row is a tree of:
- `case` on a capture, that is, a variable older than the row parameter and
  every arm binder above it (depth `d`);
- leaves that are unit jumps `br i ()` to a row or an ordered exit.

It performs no operation.

**After a valuation** (`branchSpec f`). Every capture is a constructor
term, so each scrutinee is `inl a` or `inr a` with an operation-free `a`.
`Flat.pick` follows the constructors to the selected destination, and
`Flat.pickNorm` replaces the row by that unit jump.

`FiniteCFG.branchNorm g silent` normalizes every silent row of a closed graph
this way. Visible rows and the entry are unchanged.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

variable {Φ : Type}

/-- A constructor scrutinee: `inl a` or `inr a`, operation-free. -/
def isSide {n : Nat} : LetCase.LocallyNameless.Tm Empty Φ n → Bool
  | .inl a => opFree a
  | .inr a => opFree a
  | _ => false

/-- **Open capture-branch code** at binder depth `d` above the row parameter. -/
def fwdTree {L : Nat} : Nat → {m : Nat} → Flat Φ L m → Bool
  | _, _, .br _ .unit => true
  | d, _, .case (.bv k) l r => decide (d < k.val) && fwdTree (d + 1) l && fwdTree (d + 1) r
  | _, _, _ => false

/-- **Closed branch code**: unit jumps and `case` on constructors. -/
def branchSpec {L : Nat} : {m : Nat} → Flat Φ L m → Bool
  | _, .br _ .unit => true
  | _, .case e l r => isSide e && branchSpec l && branchSpec r
  | _, _ => false

/-- The destination selected by closed branch code. -/
def _root_.Silmaril.Isotope.LambdaSSA.Flat.pick {L : Nat} : {m : Nat} → Flat Φ L m → Option (Fin L)
  | _, .br i _ => some i
  | _, .case (.inl _) l _ => l.pick
  | _, .case (.inr _) _ r => r.pick
  | _, _ => none

/-- Replace closed branch code by its selected unit jump. -/
def _root_.Silmaril.Isotope.LambdaSSA.Flat.pickNorm {L m : Nat} (f : Flat Φ L m) : Flat Φ L m :=
  match f.pick with
  | some i => .br i .unit
  | none => f

/-- **Normalize every silent row** of a closed graph to its selected jump. -/
def _root_.Silmaril.Isotope.LambdaSSA.FiniteCFG.branchNorm {n exits : Nat} (g : FiniteCFG Φ n exits 0)
    (silent : Fin n → Bool) : FiniteCFG Φ n exits 0 :=
  ⟨g.entry, fun j => if silent j then (g.block j).pickNorm else g.block j⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
