module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Defs

/-! # Ordinary typed bodies with simultaneous higher-order parameters -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
open Core

variable {n k : Nat} {F : Fragment} (S : Signature n k)

/-- Index i denotes the entire function i at the common type assignment. -/
abbrev ctx : Ctx n k := fun i => .arr (S.dom i) (S.cod i)

abbrev Bodies (F : Fragment) (S : Signature n k) :=
  (i : Fin k) → Term F (ctx S) (ctx S i)

variable {S} {D : TypeModel} {δ : TyEnv n}

def env (f : Table S δ Id) : Env δ (ctx S) := fun i x => f ⟨i, x⟩

variable (u : Bodies F S) (M : Model F) (δ : TyEnv n)

def step (f : Table S δ Id) : Table S δ Id :=
  fun x => (u x.1).eval M δ (env f) x.2

/-- The order relates tagged arguments, including across members. -/
structure Descent where
  order : WellFoundedRelation (Key S δ)
  test : DecidableRel order.rel
  depends : Local (step u M δ) order.rel

def Descent.eval (h : Descent u M δ) : Table S δ Id :=
  letI := h.test
  run (step u M δ) h.order.rel h.order.wf (fun x => ((S.cod x.1).denote δ).point)

def model (h : ∀ η, Descent u M η) : Model S.fragment := S.model fun η => (h η).eval

def solutions : Development.PrimitiveRelation F S.fragment := fun old v =>
  letI := old.types
  ∀ η, step u old.terms η (S.table v η) = S.table v η

/-- Simultaneously substitute fresh globals, shifting under binders. -/
def restored {d : Nat} {Γ : Ctx n d} (i : Fin k) : Term (F.sum S.fragment) Γ (ctx S i) :=
  Directives.Inline.subst (fun j => (S.function j).map Hom.right) ((u i).map Hom.left)

def sides (i : Fin k) :
    let T := Term (F.sum S.fragment) Fin.elim0 (ctx S i)
    T × T := ((S.function i).map Hom.right, restored u i)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
