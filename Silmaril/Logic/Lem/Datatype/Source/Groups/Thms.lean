module

public import Silmaril.Logic.Lem.Datatype.Source.Groups.Defs
public import Silmaril.Logic.Lem.Datatype.Extension.Thms
import Silmaril.Proofs.Logic.Lem.Datatype.Source.Groups

/-! # A single model realizing every admitted type declaration -/

@[expose] public section

namespace Silmaril.Logic.Lem.Datatype.Source.Groups
open Core
variable {path : Elaboration.Key} {E : Source.Env} {dss : Decls} (gs : Groups path E dss)

theorem heads {F : Source.Env} {ds : List Surface.TypeDef} (d : DeclaresAll path E ds F) :
    E.heads ⊆ F.heads := Proofs.heads d

theorem agrees (I : TypeModel) : Agrees E.heads (gs.install I) I :=
  Proofs.agrees gs I

theorem realizes (I : TypeModel) : gs.Realizes (gs.install I) :=
  Proofs.realizes gs I

variable {I : TypeModel} {F : Fragment}

theorem reduct (h : gs.Realizes I) (M : @Model I F) : (gs.model h M).reduct gs.embedding = M :=
  Proofs.reduct gs h M

def extend (hs : SchemesOver E.heads F) (M : @Model I F) : @Model (gs.install I) (gs.fragment F) :=
  gs.model (gs.realizes I) ((gs.agrees I).lift hs M)

theorem eval_extend (hs : SchemesOver E.heads F) (M : @Model I F)
    {n d : Nat} {Γ : Ctx n d} {a : Ty n} (δ : TyEnv n) (t : Term F Γ a)
    (safe : TermOver E.heads t) (ρ : @Core.Env _ _ I δ Γ) (σ : @Core.Env _ _ (gs.install I) δ Γ)
    (same : ∀ i, HEq (σ i) (ρ i)) :
    HEq (@Term.eval _ (gs.install I) _ (gs.extend hs M) δ _ _ _ (t.map gs.embedding) σ)
      (t.eval M δ ρ) := by
  let _ := gs.install I
  rw [Term.eval_map, extend, reduct]
  exact (gs.agrees I).eval_lift hs M δ t safe ρ σ same

end Silmaril.Logic.Lem.Datatype.Source.Groups
