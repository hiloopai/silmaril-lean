module

public import Silmaril.Logic.Lem.Recursion.Spine.Search.Defs

/-! # Constructor laws for a different interpretation of the imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Search.Written
open Core Pattern
variable {F : Fragment} {a k v : Ty 0} {I : TypeModel} {O : @Observations I}
  {M : @Model I F} (u : Searcher (O := O) M a k v)

abbrev tests : Op F a .bool := u.view.test
abbrev extracts : Op F a (.prod k v) := u.view.select

variable {D : TypeModel}

/-- Only the imported data, lists, pattern operations and inverse
constructor view. The guard and the recursive result are unconstrained. -/
structure Views (N : @Model D F) : Prop where
  data : N.reduct (@Includes.hom I _ _ _ _ u.data) = Data.model
  lists : N.reduct (@Includes.hom I _ _ _ _ u.lists) = Lists.model
  prim : N.reduct (@Includes.hom I _ _ _ _ u.prim) = Primitives.model
  law : ∀ {d} {Γ : Ctx 0 d} (δ : TyEnv 0) (ρ : Env δ Γ) (x : Term F Γ a) (y : Val δ (.prod k v)),
    x.eval N δ ρ = u.make.value N δ y ↔
      (tests u x).eval N δ ρ = true ∧ (extracts u x).eval N δ ρ = y

theorem reference : Views u M := ⟨u.data.agrees, u.lists.agrees, u.prim.agrees, u.view.law⟩

variable {u}

def Views.plan {N : @Model D F} (h : Views u N) : Searcher (O := (inferInstance : @Observations D)) N a k v where
  data := ⟨@Includes.hom I _ _ _ _ u.data, h.data⟩
  lists := ⟨@Includes.hom I _ _ _ _ u.lists, h.lists⟩
  prim := ⟨@Includes.hom I _ _ _ _ u.prim, h.prim⟩
  make := u.make
  view := {test := tests u, select := extracts u, law := h.law}
  compare := u.compare

theorem Views.body {N : @Model D F} (h : Views u N) : h.plan.body = u.body := rfl

end Silmaril.Logic.Lem.Recursion.Spine.Search.Written
