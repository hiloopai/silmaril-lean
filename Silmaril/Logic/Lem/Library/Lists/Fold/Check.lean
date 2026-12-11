module

public import Silmaril.Logic.Lem.Library.Lists.Fold.Literal.Thms
public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Defs

/-! # Certifying the ordinary folds in a linked development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Fold
open Core Elaboration Recursion.Spine Literal
open Inline.Check (Symbol resolve)

def template (F : Fragment) (d : Fold) : Arms F (element d) (schemeTy d) :=
  ⟨d.pos _ _, (d.seed _ _).map Hom.left, bindSelf (step _ _ d)⟩

/-- A resolved symbol whose entire polymorphic interpretation is the indicated fold. -/
abbrev Resolved (w : World) (d : Fold) :=
  {g : Symbol w (key d) (schemeTy d) // ∀ δ, g.value δ = @expected w.types 2 (element d) (result d) δ d}

/-- Check the saved expansion, without calling the interpreted symbol. -/
def check? (w : World) (on : w.rules.isSome) (d : Fold) : Option (Resolved w d) := do
  let g ← resolve w (key d) (schemeTy d)
  let q ← compile (template w.frag d)
  let ⟨h⟩ ← d.certify q
  let ⟨eq⟩ ← g.check w.symbolEq (q.body w.data w.lists)
  letI := w.types
  return ⟨g, fun δ => (congrFun eq.symm δ).trans
    (h.body w.runtime w.data w.lists (w.dataLaw on) (w.listsLaw on) δ)⟩

theorem Resolved.after {w v : World} {d : Fold} (g : Resolved w d) (e : Extension w v) (δ : TyEnv 2) :
    v.lookup (key d) = some ⟨_, e.hom _ g.val.sym⟩ ∧
    v.runtimeAt e.types_eq _ (e.hom _ g.val.sym) δ = @expected w.types 2 (element d) (result d) δ d :=
  ⟨e.lookup g.val.found, (congrFun (congrFun (congrFun e.runtime_reduct _) g.val.sym) δ).trans (g.property δ)⟩

end Silmaril.Logic.Lem.Library.Lists.Fold
