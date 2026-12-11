module

public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Defs
public import Silmaril.Logic.Lem.Reconstruction.Language.Scope

/-! # Using a declared indexed token inside an open representation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings.Indexed
open Core Elaboration

variable {D : TypeModel} {g : Store} {ns : Namespace} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {sizes : List (String × Nat)}

def tokenTerm (r : Ref (Extras.tokens g) ps.length) {a} (h : r.type = a) :
    (Demand.mk ps ls Γ a sizes true).Term g ns (.backend r.sym.val) :=
  h ▸ ⟨.form (.inr (.inl (.inl (.inl (.backend r rfl))))) (fun i => i.elim0), fun i => i.elim0⟩

private theorem quoted_eval (r : Ref (Extras.tokens g) ps.length) {a} (h : r.type = a)
    (I : Inputs D) (A : Valuation D g) (δ : TyEnv ps.length) (ρ : Env δ Γ) :
    HEq (Demand.denote (tokenTerm (ns := ns) (sizes := sizes) r h).val I A δ ρ)
      (I.tokens r.sym.val r.scheme (fun i => (r.args i).denote δ)) := by
  cases h
  exact cast_heq _ _

variable {sig : Numeric.Source.Signature} {text : String}

/-- Use the declared token at the subject's actual specialization.
It remains a closed reference even below public formals. -/
def quotation (seen : (text, sig) ∈ g.tokenFamilies) (ν : Width sig) (ls : List String)
    (Γ : Ctx sig.params.types.length ls.length) :
    (Demand.mk sig.params.types ls Γ (sig.scheme.body.erase ν.val)
      (sig.params.sizes.zip (List.ofFn ν.val)) true).Term g ns (.backend text) :=
  tokenTerm ⟨_, ⟨text, .indexed ν.val seen ν.property⟩, Ty.param⟩ (Ty.subst_id _)

theorem quotation_denote (seen : (text, sig) ∈ g.tokenFamilies) (ν : Width sig)
    (Γ : Ctx sig.params.types.length ls.length) (I : Inputs D) (A : Valuation D g)
    (δ : TyEnv sig.params.types.length) (ρ : Env δ Γ) :
    Demand.denote (quotation (ns := ns) seen ν ls Γ).val I A δ ρ =
      I.tokens text ⟨_, sig.scheme.body.erase ν.val⟩ δ :=
  eq_of_heq (quoted_eval _ _ I A δ ρ)

end Silmaril.Logic.Lem.Reconstruction.Language.Settings.Indexed
