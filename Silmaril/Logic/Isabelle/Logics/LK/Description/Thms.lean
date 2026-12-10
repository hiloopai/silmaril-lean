module

public import Silmaril.Logic.Isabelle.Logics.LK.Description.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.LK.Description.Boundary

/-! # Consequences of allowing predicate-dependent values for non-unique descriptions -/

public section

namespace Silmaril.Logic.Isabelle.Logics.LK.Description

open LK0 (DescriptionModel)
open LK0.FirstOrder (seq valid)
universe u

theorem sat_expand (M : DescriptionModel) (j : Judgment) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand M) (sentence j) ↔ valid M j :=
  Ground.concrete_iff code sound_descriptions M j

theorem valid_fixed (M : LK0.Model) (j : Judgment) :
    valid (DescriptionModel.fixed M) j ↔ sat M j := Iff.rfl

/-- Ordinary sufficiency uses the fixed-default subfamily. Necessity applies
to every interpretation of the fallback. -/
theorem pure_iff_valid {k} (h e : List (LK0.Formula k)) (ho : LK0.Native.ordinary (LK0.Native.assertion h e)) :
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq [] h e)) ↔
      ∀ M, valid M (seq [] h e) :=
  ⟨fun d M => (sat_expand.{0} M _).mp (logic_sound.{0} _ _ _ _ d (expand M) (fun _ hh => hh.elim)),
    fun hv => (LK.pure_iff_valid h e ho).mpr (fun M => hv (DescriptionModel.fixed M))⟩

theorem fixed_valid (M : LK0.Model) : sat M equation :=
  Proofs.Logic.Isabelle.Logics.LK.Description.fixed_valid M

theorem varied_refutes : ¬ valid varied equation :=
  Proofs.Logic.Isabelle.Logics.LK.Description.varied_refutes

/-- This admitted model disagrees with every fixed-default UFOL expansion. -/
theorem outside_fixed_image (M : LK0.Model) :
    ¬ ∀ j, ((rooms.{u} axioms).obj Ground.signature).Sat (expand varied) (sentence j) ↔ sat M j :=
  fun h => varied_refutes ((sat_expand varied equation).mp ((h equation).mpr (fixed_valid M)))

theorem unprovable :
    ¬ (logic.{0} axioms).Derives Ground.signature ∅ (sentence equation) :=
  fun d => varied_refutes ((sat_expand.{0} varied _).mp
    (logic_sound.{0} _ _ _ _ d (expand varied) (fun _ hh => hh.elim)))

end Silmaril.Logic.Isabelle.Logics.LK.Description
