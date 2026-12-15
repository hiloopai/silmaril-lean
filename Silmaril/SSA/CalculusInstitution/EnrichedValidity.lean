module

public import Silmaril.SSA.CalculusInstitution.Enriched
public import Silmaril.SSA.Krishnaswami.EEC.Purity.Thms

/-! # EEC† equations with the syntactic purity condition on uniformity -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Enriched

open CategoryTheory _root_.SSA

universe v u i

variable {H : Type i} (b : H → Model.{v, u}) {S T : Sig} (f : S ⟶ T)

theorem value_sound (e : Equation values S) (h : EEC.VEq EEC.Side.pure e.lhs e.rhs)
    (M : ((val b).room T).Mod) : ((val b).room T).Sat M ⟨S, f, e⟩ :=
  EEC.Interp.sound_val_pure (I := restrict f M.as.2) h

theorem computation_sound (e : Equation computations S) (h : EEC.CEq EEC.Side.pure e.lhs e.rhs)
    (M : ((cmp b).room T).Mod) : ((cmp b).room T).Sat M ⟨S, f, e⟩ :=
  EEC.Interp.sound_cmp_pure (I := restrict f M.as.2) h

end Silmaril.SSA.CalculusInstitution.Enriched
