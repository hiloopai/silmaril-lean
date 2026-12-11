module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Terms

/-! # A list function and an independent member of the same recursive group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Clauses
open Core
open Spine.Ordered (weaken)

variable {F : Fragment} {n : Nat} {a b g : Ty n}

abbrev fn (a b : Ty n) := Ty.arr (.list a) b

/-- Both candidate functions are in scope even in the empty row.
In the cons row, the two other locals are the original head and tail. -/
structure Group (F : Fragment) (a b g : Ty n) where
  peer : Term F Fin.elim0 g
  nil : Term F ((one (fn a b)).push g) b
  cons : Term F (((Spine.stepCtx a).push (fn a b)).push g) b

namespace Group
variable (e : Group F a b g)

/-- Supply the independent definition before checking descent. The
recursive parameter remains visible to the ordinary spine checker. -/
def arms : Spine.Arms F a (fn a b) :=
  let pos : Spine.Focus a (fn a b) := .here b
  let z := Directives.Inline.apply (.lam e.nil) (weaken e.peer)
  let c := Directives.Inline.apply (.lam e.cons) (weaken e.peer)
  ⟨pos, Spine.bindSelf (pos.insert z), Spine.bindSelf (pos.insert c)⟩

variable {I : TypeModel} (M : Model F) (δ : TyEnv n)

/-- Simultaneous equations on the original open rows. Neither the
fold nor any syntax checker occurs in this specification. -/
def Equations (f : Val δ (fn a b)) (h : Val δ g) : Prop :=
  h = e.peer.value M δ ∧
  f [] = e.nil.eval M δ (((emptyEnv δ).push f).push h) ∧
  ∀ (x : Val δ a) (xs : List (Val δ a)),
    let ρ := ((emptyEnv δ).push x).push (a := .list a) xs
    f (x :: xs) = e.cons.eval M δ ((ρ.push f).push h)

/-- Validity and uniqueness at all type instances and interpretations
preserving Core products, conditionals and lists. -/
def Implements (D : Hom Data.fragment F) (L : Hom Lists.fragment F)
    (body : Term F Fin.elim0 (fn a b)) : Prop :=
  ∀ (T : TypeModel), letI := T
    ∀ (N : Model F), N.reduct D = Data.model → N.reduct L = Lists.model →
      ∀ (f : Model (Spine.decl (fn a b))) (h : Model (Spine.decl g)),
        (∀ δ, e.Equations N δ (f _ .fresh δ) (h _ .fresh δ)) ↔
          f = (Elaboration.define (s := ⟨n, fn a b⟩) body).model N ∧
          h = (Elaboration.define (s := ⟨n, g⟩) e.peer).model N

/-- The linker's two conservative extensions, in installation order. -/
def model (u : Term F Fin.elim0 (fn a b)) : Model ((F.sum (Spine.decl (fn a b))).sum (Spine.decl g)) :=
  let first := (Elaboration.define (s := ⟨n, fn a b⟩) u).extend M
  (Elaboration.define (s := ⟨n, g⟩) (e.peer.map Hom.left)).extend first

end Group

/-- Retain the relative order of both disjoint list clauses and the
position of the other member. No clause is deduplicated. -/
inductive Position where
  | first | middle | last

def Position.arrange {α} (p : Position) (consFirst : Bool) (z h c : α) : List α :=
  let l := if consFirst then c else z
  let r := if consFirst then z else c
  match p with
  | .first => [h, l, r]
  | .middle => [l, h, r]
  | .last => [l, r, h]

end Silmaril.Logic.Lem.Recursion.Clauses
