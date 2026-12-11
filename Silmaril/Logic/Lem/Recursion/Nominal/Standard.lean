module

public import Silmaril.Logic.Lem.Standard.Defs

/-! # Datatype operators in a completed Standard development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal
open Core Elaboration

def constructorsOf {t r fs H} {G : Datatype.Group H} (p : Standard.Prepared t)
    (std : Component p.rules r p.types) (b : DevelopmentWith r p.types fs) (h : G.Realizes b.world.types) :
    @Pattern.Includes b.world.types _ _ b.world.runtime h.model :=
  let casesPart := p.casePart (p.syntaxPart (p.expressionPart.trans std))
  let viewPart := (Component.left (a := p.viewRules) (b := Pattern.Linker.rulesWith p.patterns t p.types) rfl).trans casesPart
  let V := p.views viewPart b.world b.files.extension.rules_eq b.files.extension.types_eq
  includeThrough V.data.includes (Datatype.Adapter.inclusion h)

theorem read_global {F : Fragment} {I : TypeModel} {M : Model F} {n d} {δ : TyEnv n}
    {Γ : Ctx n d} {a : Ty n} (c : F.Const ⟨n, a⟩) (ρ : Env δ Γ) :
    (Indreln.Binders.global c).eval M δ ρ = M _ c δ :=
  eq_of_heq ((Ref.mk _ c Ty.param).eval_term a.subst_id M δ ρ)

theorem read_through {I : TypeModel} {F G : Fragment} {M : Model G} {N : Model F}
    {n d} {δ : TyEnv n} {Γ : Ctx n d} {a : Ty n}
    (i : Pattern.Includes M N) (c : F.Const ⟨n, a⟩) (ρ : Env δ Γ) :
    (Indreln.Binders.global (i.hom _ c)).eval M δ ρ = N _ c δ :=
  (read_global _ ρ).trans (congrFun (congrFun (congrFun i.agrees _) c) δ)

end Silmaril.Logic.Lem.Recursion.Nominal
