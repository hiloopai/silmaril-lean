module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Agreement

/-! # Read original Lem vector operations from a supplied Core term -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Vectors
open Reconstruction.Expression
open Core (Term Hom)
open Elaboration (World)

variable {w : World} {ps ls : List String} {Γ : Core.Ctx ps.length ls.length}
  {a b : Core.Ty ps.length} (v : Hom Vector.fragment w.frag)

/-- All local bounds and positions are certified in the tag. -/
def ready : Condition (Closed ps) w.frag := fun _ _ => True

namespace Readback

def same (x y : Term w.frag Γ a) : Option (PLift (x = y)) :=
  (Directives.Linker.sameSyntaxWith w.symbolEq x.erase y.erase).map fun eq =>
    ⟨Term.erase_injective eq.down⟩

def argument : {b : Core.Ty ps.length} → Term w.frag Γ b → Option (Core.Ty ps.length)
  | _, .app (a := a) .. => some a
  | _, _ => none

def splitApp (a : Core.Ty ps.length) : {b : Core.Ty ps.length} → (t : Term w.frag Γ b) →
    Option {u : Term w.frag Γ (.arr a b) × Term w.frag Γ a // Term.app u.1 u.2 = t}
  | _, .app (a := c) f x => if h : c = a then some (h ▸ ⟨(f, x), rfl⟩) else none
  | _, _ => none

/-- Peel only the literal spine. The primitive heads must match, but
no comparator for the actual elements is required. -/
def elements (a : Core.Ty ps.length) : (n : Nat) → (t : Term w.frag Γ (Vector.vec a n)) →
    Option {xs : Fin n → Term w.frag Γ a // Vector.build v a n xs = t}
  | 0, t => do
    let ⟨eq⟩ ← same ((Vector.empty a).map v) t
    return ⟨Fin.elim0, eq⟩
  | n+1, t => do
    let ⟨(part, tail), ht⟩ ← splitApp (Vector.vec a n) t
    let ⟨(op, head), hp⟩ ← splitApp a part
    let ⟨ho⟩ ← same ((Vector.cons a n).map v) op
    let ⟨xs, hx⟩ ← elements a n tail
    let cs : Fin (n+1) → Term w.frag Γ a := Fin.cases head xs
    return ⟨cs, by simp only [Vector.build, cs, Fin.cases_succ, Fin.cases_zero, ho, hx, hp, ht]⟩

abbrev Offer (e : Surface.ExprNode) (t : Term w.frag Γ a) :=
  Read.Proposal w (code v) ready ⟨ls, Γ, e, a⟩ t

def atType (e : Surface.ExprNode) (t : Term w.frag Γ a) (b : Core.Ty ps.length)
    (offer : ∀ u : Term w.frag Γ b, Option (Offer v e u)) : Option (Offer v e t) :=
  if h : b = a then (h ▸ offer : ∀ u : Term w.frag Γ a, Option (Offer v e u)) t else none

end Readback
open Readback

/-- Read the element type and width from the supplied operand. Recheck
both against the source and the caller's exact primitive embedding. -/
def proposer : Read.Proposer w (X := Closed ps) (code v) ready
  | ⟨_, _, .lit (.bit b), _⟩, t => atType v _ t Vector.bit fun u => do
    let some ⟨eq⟩ := same ((Vector.bitLit b).map v) u | none
    return ⟨0, Fin.elim0, .bit, fun i => i.elim0, eq, trivial⟩
  | ⟨_, _, .vector xs, out⟩, t => do
    let some (a, _) := Adapter.vectorParts out | none
    atType v _ t (Vector.vec a xs.length) fun u => do
      let some ⟨ts, eq⟩ := Readback.elements v a xs.length u | none
      return ⟨xs.length, _, .literal, ts, eq, trivial⟩
  | ⟨_, _, .access _ first none, a⟩, t => do
    let some (_, n) := (argument t).bind Adapter.vectorParts | none
    let some ⟨i, pos⟩ := (Adapter.closedSize first).toOption | none
    if h : i < n then
      let j : Fin n := ⟨i, h⟩
      let some ⟨(op, xs), ht⟩ := splitApp (Vector.vec a n) t | none
      let some ⟨eq⟩ := same ((Vector.get a n j).map v) op | none
      return ⟨1, _, .index j pos, fun _ => xs, (congrArg (Term.app · xs) eq).trans ht, trivial⟩
    else none
  | ⟨_, _, .access _ first (some last), _⟩, t => do
    let some (a, n) := (argument t).bind Adapter.vectorParts | none
    let some ⟨lo, left⟩ := (Adapter.closedSize first).toOption | none
    let some ⟨hi, right⟩ := (Adapter.closedSize last).toOption | none
    if h : lo ≤ hi ∧ hi ≤ n then
      let k := hi - lo
      have endEq : lo + k = hi := Nat.add_sub_of_le h.1
      have fits := endEq.le.trans h.2
      atType v _ t (Vector.vec a k) fun u => do
        let some ⟨(op, xs), ht⟩ := splitApp (Vector.vec a n) u | none
        let some ⟨eq⟩ := same ((Vector.sub a n lo k fits).map v) op | none
        return ⟨1, _, .slice lo left (endEq.symm ▸ right) fits, fun _ => xs,
          (congrArg (Term.app · xs) eq).trans ht, trivial⟩
    else none
  | _, _ => none

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Vectors
