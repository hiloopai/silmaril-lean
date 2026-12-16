module

public import Silmaril.SSA.SameBaseConsequence.Defs

/-! # Reading the orbit sentences in the original computation institution -/

@[expose] public section

namespace Silmaril.SSA.SameBaseConsequence.Orbit

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA Silmaril.SSA.CalculusInstitution

universe u v
variable (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- All indexed Elgot Freyd interpretations over V, in the pure hom universe. -/
abbrev categorical := ((Freyd.iter.{v, v, u} .imp).categoricalIsos V).room signature

/-- All strong Elgot monads and primitive interpretations on the same V. -/
abbrev monadic := ((Freyd.iter .imp).monadicIsos V).room signature

variable {V} {K : IndexedElgotFreyd.{v} V} (I : Interp signature K)

/-- Environment for the open body at a closed numeral. -/
def input (n : ℕ) : 𝟙_ V ⟶ 𝟙_ V ⊗ I.ty state := lift (𝟙 _) (I.interpP (numeral n))

theorem step_eval : I.interp step = K.reidx (snd (𝟙_ V) (I.ty state)) (I.eop ()) := by
  simp only [step, Interp.interp, Interp.var_z, IndexedFreyd.pure_bind, IndexedFreyd.reidx_reidx,
    lift_snd]

theorem sat_test (n : ℕ) :
    (categorical V).Sat ⟨K, I⟩ (test n) ↔
      K.reidx (input I n) (I.interp step) = K.reidx (input I n) (K.pure (I.interpP advance)) := by
  change I.interp (.let_ (numeral n).up step) = I.interp (.let_ (numeral n).up advance.up) ↔ _
  simp only [Interp.interp, Interp.interp_up, IndexedFreyd.pure_bind, input]

theorem sat_conclusion :
    (categorical V).Sat ⟨K, I⟩ conclusion ↔
      K.reidx (input I 0) (K.iter (I.interp step)) =
        K.reidx (input I 0) (K.iter (K.pure (I.interpP advance))) := by
  change I.interp (.iter (numeral 0).up step) = I.interp (.iter (numeral 0).up advance.up) ↔ _
  simp only [Interp.interp, Interp.interp_up, IndexedFreyd.pure_bind, input]

end Silmaril.SSA.SameBaseConsequence.Orbit
