module

public import Silmaril.Logic.Lem.Library.Lists.Fold.Check
public import Silmaril.Logic.Lem.Library.Lists.Sorting.Thms
public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Thms
public import Silmaril.Logic.Lem.Standard.TheSpec.Defs

/-! # Typed templates for the saved Lem sorting definitions and insertion claim -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Sorting.Check
open Core Elaboration Recursion.Spine
open Inline.Check (Symbol)
open Inline.Literal (elt ident)
open Standard.TheSpec (every)

abbrev cmp := comparison elt
abbrev insertTy := cmp.arr (elt.arr (elt.list.arr elt.list))
abbrev sortTy := cmp.arr (elt.list.arr elt.list)
abbrev predicateTy := cmp.arr (elt.list.arr .bool)

abbrev Insertion (w : World) :=
  {g : Symbol w ["Sorting", "insertBy"] insertTy // ∀ δ, g.value δ = insertBy}

abbrev Predicate (w : World) :=
  {g : Symbol w ["Sorting", "isSortedBy"] predicateTy // ∀ δ, g.value δ = isSortedBy}

abbrev SortingRef (w : World) (name : String) :=
  {g : Symbol w ["Sorting", name] sortTy // ∀ δ, g.value δ = insertSortBy}

/-- Resolved symbols with pointwise equality at every type assignment. -/
structure Resolved (w : World) where
  sorted : Predicate w
  insert : Insertion w
  insertSort : SortingRef w "insertSortBy"
  sort : SortingRef w "sortBy"

def seed (w : World) : Term w.frag Fin.elim0 insertTy :=
  .lam (.lam (.lam (.app (.app ((Core.Lists.cons elt).map w.lists) (.var 1)) ((Core.Lists.nil elt).map w.lists))))

abbrev stepLocals := ((((stepCtx elt).push insertTy).push cmp).push elt).push elt.list

/-- The tail and its curried answer sit below the three function parameters. -/
def step (w : World) (c : w.frag.Const Cons.scheme) : Term w.frag ((stepCtx elt).push insertTy) insertTy :=
  let cons : Term w.frag stepLocals Cons.scheme.body := ident _ c
  let cmp := Term.app (.app (.var (Γ := stepLocals) 2) (.var 5)) (.var 1)
  let recCall := Term.app (.app (.app (.var (Γ := stepLocals) 3) (.var 2)) (.var 1)) (.var 4)
  let pos := Term.app (.app cons (.var 5)) recCall
  let neg := Term.app (.app cons (.var 1)) (.app (.app cons (.var 5)) (.var 4))
  .lam (.lam (.lam (.app (.app (.app ((Data.cond elt.list).map w.data) cmp) pos) neg)))

def arms (w : World) (c : w.frag.Const Cons.scheme) : Arms w.frag elt insertTy :=
  ⟨.next cmp (.next elt (.here _)), (seed w).map Hom.left, bindSelf (step w c)⟩

def solution {D : TypeModel} : @Model D (decl insertTy)
  | _, .fresh, _ => insertBy

variable {w : World} {d : Nat} {Γ : Ctx 1 d}

abbrev foldArgs : Fin 2 → Ty 1 := fun i => if i = 0 then elt.list else elt

/-- The source uses foldl at accumulator type list and element type parameter zero. -/
def foldBody (f : Fold.Resolved w .left) (i : Insertion w) : Term w.frag Fin.elim0 sortTy :=
  let r : Ref w.frag 1 := ⟨_, f.val.sym, foldArgs⟩
  let Γ := (Recursion.one cmp).push elt.list
  let go : Term _ Γ (elt.list.arr (elt.arr elt.list)) :=
    .lam (.lam (.app (.app (.app (ident _ i.val.sym) (.var 3)) (.var 0)) (.var 1)))
  .lam (.lam (.app (.app (.app (r.term (a := Fold.left.ty elt elt.list) rfl) go)
    ((Core.Lists.nil elt).map w.lists)) (.var 0)))

abbrev Patterns (w : World) := @Pattern.Includes w.types _ _ w.runtime (@Pattern.Primitives.model w.types)
abbrev sortedLocals := (((stepCtx elt).push predicateTy).push cmp).push elt.list

variable (tests : Patterns w) (on : w.rules.isSome)

/-- The inner match tests nil, then a pair of irrefutable subpatterns. -/
def sortedStep : Term w.frag ((stepCtx elt).push predicateTy) predicateTy :=
  letI := w.types
  let D : Pattern.Includes w.runtime Data.model := ⟨w.data, w.dataLaw on⟩
  let branch := Pattern.branch (Γ := sortedLocals) (r := .bool) D
  let yes := Term.bool (F := w.frag) (Γ := sortedLocals) true
  let no := Term.bool (F := w.frag) (Γ := sortedLocals) false
  let any := branch yes yes no
  let tail : Term w.frag sortedLocals elt.list := .var 3
  let empty := branch (.app ((Pattern.Primitives.empty elt).map tests.hom) tail) yes no
  let nonempty := branch (.app ((Pattern.Primitives.nonempty elt).map tests.hom) tail) (branch any any no) no
  let y := Term.app ((Data.fst elt elt.list).map w.data) (.app ((Pattern.Primitives.uncons elt).map tests.hom) tail)
  let next := branch (lem_app% (.var 1) [.var 4, y]) (lem_app% (.var 2) [.var 1, tail]) no
  .lam (.lam (branch empty yes (branch nonempty next yes)))

def sortedArms : Arms w.frag elt predicateTy :=
  ⟨.next cmp (.here _), .lam (.lam (.bool true)), bindSelf (sortedStep tests on)⟩

def sortedSolution {D : TypeModel} : @Model D (decl predicateTy)
  | _, .fresh, _ => isSortedBy

abbrev Premise (Γ : Ctx 1 d) := ((Γ.push elt.list).push elt).push cmp

variable (L : @Sugar.Library w.types _ w.runtime) (Q : @Sugar.Full w.types _ w.runtime)

def trans : Term w.frag (Premise Γ) .bool :=
  every L Q (a := elt) (every L Q (a := elt) (every L Q (a := elt)
    (lem_app% (L.binary .imp) [
      lem_app% (L.binary .conj) [lem_app% (.var 3) [.var 2, .var 1], lem_app% (.var 3) [.var 1, .var 0]],
      lem_app% (.var 3) [.var 2, .var 0]])))

/-- The unrestricted claim with the original outer and inner binder orders. -/
def matrix (r : Resolved w) : Term w.frag Γ .bool :=
  every L Q (a := elt.list) (every L Q (a := elt) (every L Q (a := cmp)
    (lem_app% (L.binary .imp) [
      lem_app% (L.binary .conj) [trans L Q, lem_app% (ident _ r.sorted.val.sym) [.var 0, .var 2]],
      lem_app% (ident _ r.sorted.val.sym) [.var 0, lem_app% (ident _ r.insert.val.sym) [.var 0, .var 1, .var 2]]])))

end Silmaril.Logic.Lem.Library.Lists.Sorting.Check
