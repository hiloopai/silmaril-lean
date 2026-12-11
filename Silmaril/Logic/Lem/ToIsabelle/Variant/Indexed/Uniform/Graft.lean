module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Links
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The two canonical symbols of the polymorphic client -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform
open Core Shallow
set_option maxRecDepth 30000
attribute [local irreducible] before after

abbrev α : Ty 1 := .param 0
abbrev growTy (t : Ty 1) : Ty 1 := .arr α (.arr α t)
abbrev fetchTy (t : Ty 1) : Ty 1 := .arr α (.arr t α)

structure Graft (w : Elaboration.World) where
  tree : Ty 1
  plant : w.frag.Const ⟨1, growTy tree⟩
  read : w.frag.Const ⟨1, fetchTy tree⟩
  grow_found : w.lookup ["Graft", "grow"] = some ⟨_, plant⟩
  fetch_found : w.lookup ["Graft", "fetch"] = some ⟨_, read⟩

def graft? {ss} (d : Standard.Linked .isabelle ss) : Option (Graft d.development.world) := do
  let ⟨⟨1, .arr _ (.arr t _)⟩, _⟩ ← d.development.world.lookup ["Graft", "fetch"] | none
  let g ← value? d.development ["Graft", "grow"] ⟨1, growTy t⟩
  let f ← value? d.development ["Graft", "fetch"] ⟨1, fetchTy t⟩
  if e : g.key = ["Graft", "grow"] ∧ f.key = ["Graft", "fetch"] then
    return ⟨t, g.symbol, f.symbol, (congrArg _ e.1.symm).trans g.found, (congrArg _ e.2.symm).trans f.found⟩
  else none

def src := (graft? before).get (by lem_rfl)
def dst := (graft? after).get (by lem_rfl)

attribute [local irreducible] src dst

theorem nominal : src.tree = .named ⟨["Vine"], "vine", 1, 1⟩ (fun _ => 2) (fun _ => α) ∧
    dst.tree = .named ⟨["Layers"], "vine", 1, 0⟩ Fin.elim0 (fun _ => α) := by decide +kernel

namespace Graft
variable {w : Elaboration.World} (g : Graft w) (δ : TyEnv 1)

abbrev Tree := @Val _ w.types δ g.tree

def grow : (δ 0).carrier → (δ 0).carrier → g.Tree δ := w.runtime _ g.plant δ
def fetch : (δ 0).carrier → g.Tree δ → (δ 0).carrier := w.runtime _ g.read δ

abbrev Γ : Ctx 1 3 := fun _ => α
def lhs : Term w.frag Γ α :=
  let f := (Ref.mk _ g.read Ty.param).term (Ty.subst_id _)
  let p := (Ref.mk _ g.plant Ty.param).term (Ty.subst_id _)
  .app (.app f (.var 0)) (.app (.app p (.var 1)) (.var 2))

private theorem eval_ref (t : Ty 1) (z : w.frag.Const ⟨1, t⟩) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    ((Ref.mk _ z Ty.param).term (Ty.subst_id t)).eval w.runtime δ ρ = w.runtime _ z δ := by
  let _ := w.types; exact eq_of_heq (Ref.eval_term _ _ w.runtime δ ρ)

theorem equation (proof : ∀ θ d f x, g.fetch θ d (g.grow θ f x) = x) :
    family.holds (Development.runtime w) (comparison g.lhs (.var 2)) := by
  apply (comparison_iff ..).mpr; intro θ ρ
  simp only [lhs, Term.eval, eval_ref]; exact proof θ _ _ _

end Graft
end Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform
