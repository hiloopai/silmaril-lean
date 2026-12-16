module

public import Silmaril.SSA.CalculusInstitution.Inlined
public import Silmaril.SSA.CalculusInstitution.ModelReduct
public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

/-!
# Neel Krishnaswami's direct equations with relational interpretations

See `NOTICES/KrishnaswamiSSA` for provenance. Sentences are actual
λ_iter equations at a common context and result. Signature change
substitutes through the two terms, including under binders.
-/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution

open CategoryTheory Logic.Institution CalculusInstitution _root_.SSA

universe u

/-- All relational interpretations, with the existing morphisms of
indexed Elgot Freyd models. The value category and background are fixed. -/
abbrev background (_ : Unit) := TypeModel.rel.{u}
abbrev Model (S : Sig) := Freyd.Model background.{u} S
abbrev models := Freyd.groupoids background.{u}
abbrev Source (ε : Eff) (S : Sig) := Equation (direct ε) S

/-- Interpret both terms at every well-typed input, including open inputs. -/
def holds {S ε} (M : Model.{u} S) (e : Source ε S) : Prop :=
  M.interp.interp e.lhs = M.interp.interp e.rhs

theorem holds_map {S T ε} (f : SigMap S T) (M : Model.{u} T) (e : Source ε S) :
    holds M (f.equation e) ↔ holds (M.restrict f) e :=
  (eq_iff_of_heq (f.interp_tm M.interp e.lhs) (f.interp_tm M.interp e.rhs)).symm

def source (ε : Eff) : ClassicInstitution Sig where
  Sen := (Inlined.iterAction ε).equations
  Mod := models.{u}
  Sat _ := holds
  satisfaction := holds_map

end Silmaril.SSA.CompiledInstitution
