module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Expressions
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Maps.Expressions

/-! # Composing checked updates, folds and quantified counterexamples -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
open Core Elaboration Literals
variable {w : World} (i : Input w)

theorem reject (Q : Full i) (a b : Bool) (rest : Term w.frag tests .bool) :
    i.v (universalTest i Q a b rest) = false :=
  Proofs.reject i Q a b rest

theorem values {a : Ty 0} (xs : List (Atom i a)) :
    (xs.map Read.term).map (fun u => i.v u) = xs.map Read.out :=
  Proofs.values i xs

theorem folded_value (f : Fold w) (s : Slot i .mapInsert) (c d : Term w.frag foldCtx .bool)
    (z : Table i .bool) (xs : List (Atom i pairTy)) :
    i.v (folded i f s c d z xs) = Map.read (updates (xs.map Read.out) z.out) :=
  Proofs.folded_value i f s c d z xs

def reject? (u : Raw w) : Option (Atom i .bool) := do
  let .app (.global r) (.lam _ (.app (.app _ (.app _ (.lam _ (.app (.app _ (.app (.app _ y) _)) _)))) _)) :=
    u | none
  let rest ← y.check tests .bool
  let Q ← full? i r
  [(false, false), (true, false), (true, true)].findSome? fun (a, b) =>
    fit i u ⟨universalTest i Q a b rest, false, reject i Q a b rest⟩

def pair (k : Atom i .nat) (v : Atom i .bool) : Atom i pairTy :=
  letI := types i.base
  ⟨lem_app% ((Data.pair _ _).map i.L.data.hom) [k.term, v.term], (k.out, v.out), by
    change ((Data.pair .nat .bool).map i.L.data.hom).eval i.model Fin.elim0 (Recursion.emptyEnv _) _ _ = _
    erw [i.L.data.eval]
    exact congrArg₂ Prod.mk k.law v.law⟩

def pair? (ks : List Nat) (u : Raw w) : Option (Atom i pairTy) := do
  let .app (.app _ x) y := u | none
  return pair i (← number? i ks x) (← bit? i y)

/-- Read candidate elements. The parent checks the full list and both
constructors when comparing the rebuilt term. -/
def elements? {a : Ty 0} (read : Raw w → Option (Atom i a)) :
    Nat → Raw w → Option (List (Atom i a))
  | _, .global _ => some []
  | n+1, .app (.app _ x) xs => do return (← read x) :: (← elements? read n xs)
  | _, _ => none

def listMap? (ks : List Nat) (fold? : Option (Fold w)) (u : Raw w) : Option (Table i .bool) := do
  let .app (.app (.app _ (.lam _ (.lam _ (.app (.app (.app _ c) yes) _)))) (.app _ d)) xs := u | none
  let .app (.app (.app (.app _ dict) _) _) _ := yes | none
  let f ← fold?
  let s ← slot? i .mapInsert
  let c ← c.check foldCtx .bool
  let dict ← dict.check foldCtx .bool
  let z := zero (a := .bool) (← slot? i .mapEmpty) (← d.check Fin.elim0 .bool)
  let ys ← elements? i (pair? i ks) 12 xs
  fit i u ⟨folded i f s c dict z ys, updates (ys.map Read.out) z.out, folded_value i f s c dict z ys⟩

/-- The recursion bound limits work. Exhaustion is inconclusive. -/
def table? (ks : List Nat) (fold? : Option (Fold w)) : Nat → Raw w → Option (Table i .bool)
  | 0, _ => none
  | n+1, u => do
    match u with
    | .app (.app (.app (.app _ d) x) y) z =>
      let s ← slot? i .mapInsert
      fit i u (put s (← d.check Fin.elim0 .bool) (← number? i ks x) (← bit? i y) (← table? ks fold? n z))
    | .app (.app (.app _ (.lam ..)) _) _ => listMap? i ks fold? u
    | .app (.app (.app _ d) (.lam ..)) z =>
      let s ← slot? i .map
      fit i u (applyMap s (← d.check Fin.elim0 .bool) (negate i) (← table? ks fold? n z))
    | .app (.app (.app _ d) x) y =>
      let d ← d.check Fin.elim0 .bool
      if i.target == .hol then
        fit i u (eraseSwap (← slot? i .deleteSwap) d (← table? ks fold? n x) (← number? i ks y))
      else
        fit i u (erase (← slot? i .delete) d (← number? i ks x) (← table? ks fold? n y))
    | .app _ d => fit i u (zero (← slot? i .mapEmpty) (← d.check Fin.elim0 .bool))
    | _ => none

def mapEq? (read : Raw w → Option (Table i .bool)) (u : Raw w) : Option (Atom i .bool) := do
  let .app (.app op x) y := u | none
  let x ← read x
  let y ← read y
  compare? (α := Finite Bool) (a := tab) faithful x y op

def negated (v : Atom i .bool) : Atom i .bool :=
  letI := types i.base
  ⟨.app (negate i).term v.term, !(show Bool from v.out), by
    change i.v (negate i).term (i.v v.term) = _
    rw [(negate i).law, v.law]
    rfl⟩

def withNegation (read : Raw w → Option (Atom i .bool)) : Nat → Raw w → Option (Atom i .bool)
  | n+1, u@(.app (.app (.app _ x) (.bool false)) (.bool true)) => do
    fit i u (negated i (← withNegation read n x))
  | _, u => read u

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
