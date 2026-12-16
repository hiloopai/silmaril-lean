module

public import Silmaril.SSA.HigherEEC.Instructions
public import Silmaril.SSA.Krishnaswami.EEC.Purity.Thms
public import Silmaril.SSA.Krishnaswami.Model.ConsistentEEC.Thms

/-! # Stored computation example from Neel Krishnaswami's purity discussion (§8.12) -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Examples

open _root_.SSA (Sig Model)
open _root_.SSA.EEC _root_.SSA.TypeModel CategoryTheory

variable (S : Sig)

/-- Release the incoming unit and force the stored thunk. No instruction or loop occurs. -/
def resume : Cmp S [.U (.F .unit)] (some (.F .unit)) (.F .unit) :=
  .lettens .stoup (.letstar .stoup (.force (.var (.s .z))))

theorem resume_excluded : (resume S).isPure = false := rfl

variable [IsEmpty S.POp]

def resumeK := Model.toK ((relInterp S).ret (.ret .unit)) ((relInterp S).ret (.ret .unit))
  ((relInterp S).interpC (resume S))

/-- At an empty stored relation even the unit result is unavailable. -/
theorem resume_empty :
    ¬ resumeK S ((PUnit.unit, fun _ _ => False), PUnit.unit) PUnit.unit (PUnit.unit, PUnit.unit) := by
  rintro ⟨_, _, _, ⟨_, _, _, _, _, _, h⟩, _⟩
  exact h

theorem resume_not_pure : ¬ ∃ v, resumeK S = relElgot.Kd.pure v := by
  rintro ⟨v, h⟩
  apply resume_empty S
  rw [h]; rfl

/-- Even the full source theory cannot turn this application into a pure term. -/
theorem resume_no_pure_equivalent (t : Cmp S [.U (.F .unit)] (some (.F .unit)) (.F .unit))
    (ht : t.isPure = true) : ¬ CEq Side.pure (resume S) t := by
  intro h; apply resume_not_pure S
  rw [resumeK, Interp.sound_cmp_pure (I := relInterp S) h]
  exact (relInterp S).toK_pure_ret (S₁ := .ret .unit) (S₁' := .ret .unit) t ht

end Silmaril.SSA.HigherEEC.Examples
