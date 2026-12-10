module

public import Silmaril.Logic.Lem.Recursion.Spine.Check
public import Silmaril.Logic.Lem.Recursion.Reify.Defs

/-! # Reducing a curried structural definition to a checked recursive group -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine

open Core

variable {n : Nat} {F : Fragment} {a t : Ty n} {I : TypeModel}

abbrev stepCtx (a : Ty n) := (one a).push (.list a)

/-- Both arms abstract all source parameters in their declared order. -/
structure Arms (F : Fragment) (a t : Ty n) where
  pos : Focus a t
  nil : Term (F.sum (decl t)) Fin.elim0 t
  cons : Term (F.sum (decl t)) (stepCtx a) t

def Arms.value (e : Arms F a t) (M : Model (F.sum (decl t))) (δ : TyEnv n) :
    List (Val δ a) → Val δ t
  | [] => e.nil.value M δ
  | x :: xs => e.cons.eval M δ (((emptyEnv δ).push x).push xs)

/-- Original equations at every type instance and every value of all
curried arguments. The matched input remains available to the body. -/
def Arms.Valid (e : Arms F a t) (M : Model (F.sum (decl t))) : Prop :=
  ∀ δ xs, e.pos.At xs (M _ (.inr .fresh) δ) (e.value M δ xs)

def context (F : Fragment) (a t : Ty n) : Context F a t (stepCtx a) ((stepCtx a).push t) :=
  ⟨.var 0, Directives.Inline.shift (stepCtx a) t, .var 0⟩

structure Compiled (e : Arms F a t) where
  base : Term F Fin.elim0 t
  step : Term F ((stepCtx a).push t) t
  nil : base.map Hom.left = e.nil
  cons : Uses e.pos (context F a t) e.cons step none

def compile (e : Arms F a t) : Option (Compiled e) := do
  let ⟨u, hu⟩ ← Reify.oldTerm (G := decl t) Fin.elim0 t e.nil.erase
  let ⟨v, none, hv⟩ ← project e.pos (context F a t) e.cons | none
  return ⟨u, v, Term.erase_injective hu, hv⟩

def sig (a t : Ty n) : Signature n 1 := ⟨fun _ => .list a, fun _ => t⟩

namespace Compiled

variable {e : Arms F a t} (q : Compiled e)

/-- Each cons obtains a function on the smaller list. Its arguments
are supplied by the original expression, possibly under more binders. -/
def group : Group F (sig a t) :=
  ⟨fun _ => .list (.ret q.base) (.call 0 (.var 0) (.ret q.step))⟩

theorem checked : q.group.structural = true := rfl

variable (M : Model F) (δ : TyEnv n)

def table (xs : List (Val δ a)) : Val δ t :=
  q.group.evalStructural q.checked M δ ⟨0, xs⟩

def implementation : Model (decl t)
  | _, .fresh, δ => e.pos.diagonal (q.table M δ)

/-- The designated reference uses well-founded evaluation of the same
demand tree, ordered by the length of the selected input. -/
def reference : Model (decl t)
  | _, .fresh, δ => e.pos.diagonal fun xs =>
    q.group.evalWF M δ (measure rank).wf (q.group.structural_decreases q.checked M δ) ⟨0, xs⟩

end Compiled
end Silmaril.Logic.Lem.Recursion.Spine
