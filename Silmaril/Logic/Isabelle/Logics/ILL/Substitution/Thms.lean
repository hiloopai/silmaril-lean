module

public import Silmaril.Logic.Isabelle.Logics.ILL.Substitution.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Substitution.Rules

/-! # ILL substitutions and the boundary of completeness for resource semantics -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ILL

namespace Substitution

theorem step (σ : Substitution) {r js j} (h : Step r js j) :
    Step r (js.map σ.judgment) (σ.judgment j) :=
  Proofs.Logic.Isabelle.Logics.ILL.map_step σ h

def released (σ : Substitution) : system.Hom system :=
  ⟨σ.judgment, id, fun _ _ _ h => σ.step h⟩

def companion (σ : Substitution) : restricted.Hom restricted :=
  ⟨σ.judgment, id, fun _ _ _ h => ⟨h.1, σ.step h.2⟩⟩

theorem sound (σ : Substitution) :
    restricted.LocallySound (fun (m : Model) j => sat m (σ.judgment j)) :=
  fun m r ps j h hp => locallySound m r _ _ (σ.companion.map_instance r ps j h)
    (List.forall_mem_map.mpr hp)

end Substitution

namespace Restricted

universe u

/-- The source rules cannot distinguish these two constants from freely
substitutable atoms. The resource interpretation assigns them fixed meanings. -/
def eraseUnits : Substitution := { top := .zero, eye := .zero }

theorem eye_valid (m : Model) : sat m (.seq [] .eye) := fun _ h => h

theorem top_valid (m : Model) : sat m (.seq [] .top) := fun _ _ => trivial

theorem pure_not_eye :
    ¬ (logic.{0} axioms).Derives Ground.signature ∅ (sentence (.seq [] .eye)) :=
  fun d => refute (no_resource_model tokens)
    (eraseUnits.companion.derives ((Ground.derives_empty_iff restricted code _).mpr d))

theorem pure_not_top :
    ¬ (logic.{0} axioms).Derives Ground.signature ∅ (sentence (.seq [] .top)) :=
  fun d => refute (no_resource_model tokens)
    (eraseUnits.companion.derives ((Ground.derives_empty_iff restricted code _).mpr d))

noncomputable def countermodel : ((rooms.{u} axioms).obj Ground.signature).Mod :=
  Ground.expand restricted code (Ground.theoryOf eraseUnits.sound tokens)

theorem countermodel_rejects : ¬ ((rooms.{u} axioms).obj Ground.signature).Sat
    countermodel (sentence (.seq [] .eye)) :=
  fun h => no_resource_model tokens ((Ground.concrete_iff code eraseUnits.sound tokens _).mp h)

/-- An admitted Pure model of the 24 rules disagrees with every resource model. -/
theorem outside_resource_image (m : Model) :
    ¬ ∀ j, ((rooms.{u} axioms).obj Ground.signature).Sat countermodel (sentence j) ↔ sat m j :=
  fun h => countermodel_rejects ((h _).mpr (eye_valid m))

end Restricted
end Silmaril.Logic.Isabelle.Logics.ILL
