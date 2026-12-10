module

public import Silmaril.Logic.Lem.Recursion.Spine.Thms

/-! # A closed Core implementation of structural recursion -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine

open Core Indreln.Binders
open Directives.Inline (shift)

variable {n : Nat} {F : Fragment} {a t : Ty n}

/-- Abstract the parameters in their original order. At the focus,
supply the same list to the table and to the resulting function. -/
def Focus.close {d : Nat} {Γ : Ctx n d} : {t : Ty n} →
    Focus a t → Term F Γ (.arr (.list a) t) → Term F Γ t
  | _, .here _, u => .lam (.app (.app (rename (shift Γ _) u) (.var 0)) (.var 0))
  | _, .next b r, u =>
    let v := rename ((shift Γ b).comp (shift (Γ.push b) (.list a))) u
    .lam (r.close (.lam (.app (.app v (.var 0)) (.var 1))))

/-- When the list is first, all recursive uses start with `f xs`.
Evaluate it once and retain the result under the original list binder.
Arguments before the list can vary, so leave those spines unchanged. -/
def Focus.share {d : Nat} {Γ : Ctx n d} : {t : Ty n} →
    Focus a t → Term F Γ (.list a) → Term F Γ t → Term F Γ t
  | _, .here _, xs, f => Term.letIn (.app f xs) (.lam (.var 1))
  | _, .next .., _, f => f

namespace Compiled

variable {e : Arms F a t} (q : Compiled e) (data : Hom Data.fragment F) (lists : Hom Lists.fragment F)

abbrev state (a t : Ty n) := Ty.prod (.list a) t

/-- A right fold retains the tail itself alongside the smaller
curried answer. Both are available to the checked step. -/
def seed : Term F Fin.elim0 (state a t) :=
  .app (.app ((Data.pair _ _).map data) ((Lists.nil a).map lists)) q.base

def roll : Term F Fin.elim0 (.arr a (.arr (state a t) (state a t))) :=
  let Γ := (one a).push (state a t)
  let xs : Term F Γ (.list a) := .app ((Data.fst _ _).map data) (.var 0)
  let ans : Term F Γ t := .app ((Data.snd _ _).map data) (.var 0)
  let whole := Term.app (.app ((Lists.cons a).map lists) (.var 1)) xs
  let body := rename (shift (one a) (state a t)) (.lam (.lam q.step))
  let next := Term.app (.app body xs) (e.pos.share xs ans)
  .lam (.lam (.app (.app ((Data.pair _ _).map data) whole) next))

def fold : Term F Fin.elim0 (.arr (.list a) (state a t)) :=
  .app (.app ((Lists.foldr a _).map lists) (q.roll data lists)) (q.seed data lists)

def body : Term F Fin.elim0 t :=
  let u := rename (shift Fin.elim0 (.list a)) (q.fold data lists)
  e.pos.close (.lam (.app ((Data.snd _ _).map data) (.app u (.var 0))))

end Compiled
end Silmaril.Logic.Lem.Recursion.Spine
