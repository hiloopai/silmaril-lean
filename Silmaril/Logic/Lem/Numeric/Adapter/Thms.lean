module

public import Silmaril.Logic.Lem.Numeric.Adapter.Defs

/-! # Observations of linked numeric symbols -/

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration (Frame Key Namespace components)
open Core (Ctx Term TyEnv Env)

variable {w : Frame}
    {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {e : Surface.ExprNode} {a : Core.Ty ps.length} {t : Term w.frag Γ a}

/-- The same assignment and ordinary arguments work in every environment.
Heterogeneous equality accounts for Core's carrier transport at instantiation. -/
theorem Call.denotes (h : Call w ns ps ls Γ e t) :
    letI := w.types
    ∃ p x f, e = .ident p ∧ ls.finIdxOf? p.root.val = none ∧
      ns.Resolves (components p) x ∧ w.familyAt x = some f ∧
      ∃ (ν : Assignment f.lengths) (ok : Satisfies f.scheme.ranges ν) (τ : Fin f.arity → Core.Ty ps.length),
        a = (f.scheme.body.erase ν).subst τ ∧
        ∀ (δ : TyEnv ps.length) (ρ : Env δ Γ),
          HEq (t.eval w.runtime δ ρ) (w.runtime _ (f.symbol ν ok) (fun i => (τ i).denote δ)) := by
  cases h with
  | instanceOf ν ok τ free resolved found =>
    exact ⟨_, _, _, rfl, free, resolved, found, ν, ok, τ, rfl, fun _ _ => cast_heq _ _⟩

/-- A later file extension keeps the original lexical derivation and its
entire family of meanings, irrespective of subsequent visible shadowing. -/
theorem Defines.later {T : Core.TypeModel} {s : Elaboration.Scope} {x : String} {rhs : Surface.Expr}
    {v u : Elaboration.World} (e : Elaboration.Extension v u) (h : Defines T w s x rhs v.frame) :
    Defines T w s x rhs u.frame := by
  obtain ⟨nc, fresh, unused, b, hw, hv, agrees, i, found⟩ := h
  exact ⟨nc, fresh, unused, b, hw, e.types_eq.trans hv, agrees, e.includes hv i, e.family found⟩

end Silmaril.Logic.Lem.Numeric.Adapter
