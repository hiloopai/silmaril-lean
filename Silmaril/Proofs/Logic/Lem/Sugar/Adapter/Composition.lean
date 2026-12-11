module

public import Silmaril.Logic.Lem.Sugar.Adapter.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Policy
public import Silmaril.Logic.Lem.Pattern.Linker.Defs

public section
namespace Silmaril.Logic.Lem.Sugar.Adapter.Proofs
open Core
variable {t : Surface.Target} {p : Profile}

theorem datatypes (P : Datatype.Adapter.Prepared) : Governed p (P.rules t) := by
  intro f ns ps ls Γ e h a u
  refine ⟨id, fun cs z => ?_⟩
  cases z with
  | split _ eq => cases e <;> cases h <;> cases eq
  | _ => cases h

theorem patterns (P : Pattern.Linker.Profile) (D : TypeModel) :
    Governed p (Pattern.Linker.rulesWith P t D) := by
  intro f ns ps ls Γ e h a u
  refine ⟨id, fun cs z => ?_⟩
  obtain ⟨_, _, _, s, z⟩ := z
  generalize s.inward u = v at z
  cases z with
  | input _ _ _ he _ _ _ => cases he <;> cases h
  | function _ _ _ he _ _ _ => cases he <;> cases h

end Silmaril.Logic.Lem.Sugar.Adapter.Proofs
