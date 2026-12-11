module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Defs

/-! # One ordered curried body in an arbitrary outer telescope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses
open Core
open Pattern.Linker (Telescope)
open Pattern.Expression (packed pack)

variable {D : TypeModel} {F : Fragment} {M : Model F} {ps : List String}
  {O : @Pattern.Observations D} {R : Pattern.Resolver M ps.length}
  {l : Pattern.Locals ps.length} {rows : Pattern.Expression.Rows}
  {n d : Nat} {ts : Ctx ps.length (n+1)} {r a : Ty ps.length}

namespace Body

def transport {u v : Telescope ps.length} (e : u = v) (t : Term F u.2 a) : Term F v.2 a :=
  cast (congrArg (fun z : Telescope ps.length => Term F z.2 a) e) t

def pull {u v : Telescope ps.length} (e : u = v) (δ : TyEnv ps.length) (ρ : Env δ v.2) : Env δ u.2 :=
  cast (congrArg (fun z : Telescope ps.length => Env δ z.2) e.symm) ρ

theorem eval_transport {u v : Telescope ps.length} (e : u = v) (t : Term F u.2 a)
    (δ : TyEnv ps.length) (ρ : Env δ v.2) :
    (transport e t).eval M δ ρ = t.eval M δ (pull e δ ρ) := by cases e; rfl

variable {Γ : Ctx ps.length d} (scope : (⟨_, l.ctx⟩ : Telescope ps.length) = ⟨_, Γ⟩)
  (arr : Ty.arrows ts r = a) (L : Pattern.Includes M Lists.model)
  (A : Pattern.Source.Arms (ps := ps) R l (packed ts) rows) (u : ∀ j, (A.sites r j).Code F)

def compile : Term F Γ a :=
  arr ▸ transport scope (Pattern.Source.functionCode R L ts (A.clauses u))

def observe (δ : TyEnv ps.length) : Val δ a ≃ (Env δ ts → Val δ r) :=
  (Equiv.cast (congrArg (Val δ) arr.symm)).trans (Datatype.uncurried δ ts r)

theorem observe_eq (δ : TyEnv ps.length) :
    ⇑(observe (D := D) arr δ) = fun v => Curried.uncurry δ ts r (arr.symm ▸ v) := by
  cases arr; rfl

theorem value (δ : TyEnv ps.length) (ρ : Env δ Γ) (xs : Env δ ts) :
    observe arr δ ((compile scope arr L A u).eval M δ ρ) xs =
      A.select δ (fun j => (u j).eval M δ) (pull scope δ ρ) (pack δ ts xs) (r.denote δ).point := by
  cases arr
  change Curried.uncurry δ ts r ((transport scope _).eval M δ ρ) xs = _
  rw [eval_transport, Pattern.Source.functionCode_select]

end Body

/-- The ordinary matrix uses exactly this code with only peer locals. -/
theorem Matrix.compiles {w s bs xs S e} {h : Header w s bs ps xs S e}
    {M : @Model D w.frag} {R : Pattern.Resolver M ps.length} {X}
    (m : Matrix h R X) (i) :
    m.bodies i = Body.compile (peers xs S).property.types (arrow h.args i)
      ⟨w.lists, m.lists⟩ (m.arms i) (m.emitted i) := rfl

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses
