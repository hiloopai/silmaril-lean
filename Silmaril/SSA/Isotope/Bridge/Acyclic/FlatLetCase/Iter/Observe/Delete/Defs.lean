module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Defs

/-! # Deleting the terminating silent rows, farthest first

Over #8156's forwarding interface:
- `terminates s`: silent `s` reaches a visible row or an ordered exit;
- `termRank s`: how many of the forwards `0, …, n` from `s` stay silent.
  Along a forward into a terminating row, it drops by exactly one.
- `deletionOrder`: the terminating rows, farthest first (rank non-increasing).
- `FiniteCFG.deleted`: inline the terminating rows in that order (#8140).
- `Flat.redirect F`: replace each jump into a row `r` with `F r = some c` by
  `let x := a; c[x]`. It describes the deleted graph exactly.
- `FiniteCFG.classified g silent spin`: inline the terminating rows in that
  order (#8140), then collapse the diverging rows to `spin` (#8146).
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA

universe u

variable {Φ : Type u} {n exits : Nat} (g : FiniteCFG Φ n exits 0) (silent : Fin n → Bool)

/-- A silent row that reaches a visible row or an ordered exit. -/
def terminates (s : Fin n) : Bool := silent s && !diverges g silent s

/-- **Distance to the terminal**, plus one. -/
def termRank (s : Fin n) : Nat := (List.range (n + 1)).countP fun k => (iterNext g silent s k).isSome

/-- **The deletion order**: terminating rows, farthest first. -/
def deletionOrder : List (Fin n) :=
  ((List.finRange n).filter (terminates g silent)).mergeSort
    fun a b => decide (termRank g silent b ≤ termRank g silent a)

/-- The terminating rows inlined away, farthest first. -/
def FiniteCFG.deleted : FiniteCFG Φ n exits 0 := g.inlineRowsAll (deletionOrder g silent)

/-- **The classified graph**: terminating rows inlined away, diverging rows
collapsed to `spin`. -/
def FiniteCFG.classified (spin : Fin n) : FiniteCFG Φ n exits 0 :=
  (g.deleted silent).collapseSelf (diverges g silent) spin

/-- **Redirect jumps** through a partial table of row codes: a jump `br r a`
with `F r = some c` becomes `let x := a; c[x]`. Other jumps, including every
ordered exit, are unchanged. -/
def Flat.redirect (F : Fin n → Option (Flat Φ (n + exits) 1)) :
    {m : Nat} → Flat Φ (n + exits) m → Flat Φ (n + exits) m
  | _, .br i a =>
      if h : i.val < n then
        (match F ⟨i.val, h⟩ with
          | some c => .let₁ a (c.bsubst fun _ => .bv 0)
          | none => .br i a)
      else .br i a
  | _, .let₁ a b => .let₁ a (redirect F b)
  | _, .let₂ a b => .let₂ a (redirect F b)
  | _, .case e l r => .case e (redirect F l) (redirect F r)

/-- The final code of each terminating row (dead after deletion). -/
def deletedCode (r : Fin n) : Option (Flat Φ (n + exits) 1) :=
  if terminates g silent r then some ((g.deleted silent).block r) else none

end Silmaril.Isotope.LambdaSSA

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

variable {α Φ : Type} [HasTy Φ (Ty α)] {n exits : Nat} {g : FiniteCFG Φ n exits 0} {R : Fin n → Ty α}
  {D : Fin exits → Ty α}

/-- The typing witness of the classified graph. -/
def Witness.classified (w : Witness g BoundCtx.nil R D) (silent : Fin n → Bool) (spin : Fin n)
    (hspin : R spin = .unit) : Witness (g.classified silent spin) BoundCtx.nil R D :=
  (w.inlineRowsAll (deletionOrder g silent)).collapseSelf (diverges g silent) spin hspin

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
