module

public import Silmaril.Logic.Lem.Recursion.Ranked.Inspect
public import Silmaril.Logic.Lem.Sugar.Operators.Thms

/-! # Recognize full Leibniz equality without executing a quantifier -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked
open Core Directives
open Elaboration (World)

abbrev cmp (a : Ty 0) := Ty.arr a (.arr a .bool)
abbrev allScheme : Scheme := ⟨1, .arr (.arr (.param 0) .bool) .bool⟩

variable (w : World) (on : w.rules.isSome) {a : Ty 0}

def full (r : Ref w.frag 0) : Option (@Sugar.Full w.types _ w.runtime) := do
  let _ := w.types
  if h : r.scheme = allScheme then
    let c := h ▸ r.sym
    let .universal law := w.observe allScheme c | none
    return ⟨fun _ q => match q with | .all => c, by funext s q; cases q; exact eq_of_heq law⟩
  else none

def library : @Sugar.Library w.types _ w.runtime :=
  letI := w.types
  ⟨⟨w.data, w.dataLaw on⟩, ⟨w.lists, w.listsLaw on⟩⟩

def leibniz (q : @Sugar.Full w.types _ w.runtime) : Term w.frag Fin.elim0 (cmp a) :=
  letI := w.types
  .lam ((library w on).singleton (.full q) (.var 0))

def Equality (t : Term w.frag Fin.elim0 (cmp a)) : Prop :=
  letI := w.types
  ∀ x y, t.value w.runtime Fin.elim0 x y = true ↔ x = y

theorem leibniz_law (q : @Sugar.Full w.types _ w.runtime) : Equality w (leibniz (a := a) w on q) := by
  let _ := w.types
  intro x y
  exact Sugar.eval_singleton (library w on) Fin.elim0 ((emptyEnv Fin.elim0).push (a := a) x) (.full q) (.var 0) y

def comparator (t : Term w.frag Fin.elim0 (cmp a)) : Option (PLift (Equality w t)) := do
  let _ := w.types
  let b := Linker.beta t
  let .lam _ (.lam _ (.app (.global r) _)) := b.erase | none
  let q ← full w r
  let u := leibniz (a := a) w on q
  let ⟨eq⟩ ← Linker.sameSyntaxWith w.symbolEq b.erase (Linker.beta u).erase
  have v : t.value w.runtime Fin.elim0 = u.value w.runtime Fin.elim0 :=
    ((Linker.eval_beta w.runtime Fin.elim0 _ t).symm.trans
      (congrArg (fun x => x.value w.runtime Fin.elim0) (Term.erase_injective eq))).trans
      (Linker.eval_beta w.runtime Fin.elim0 _ u)
  return ⟨fun x y => by rw [v]; exact leibniz_law w on q x y⟩

def equality : Nat → (t : Term w.frag Fin.elim0 (cmp a)) → Option (PLift (Equality w t))
  | 0, t => comparator w on t
  | k+1, t => comparator w on t <|> do
    let _ := w.types
    let u := field w on t
    let ⟨law⟩ ← equality k u.val
    return ⟨fun x y => by rw [← u.property]; exact law x y⟩

end Silmaril.Logic.Lem.Recursion.Ranked
