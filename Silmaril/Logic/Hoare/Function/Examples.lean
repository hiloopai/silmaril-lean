module

public import Silmaril.Logic.Hoare.Function.Thms

/-! # Why a precondition guard and decoding coverage are needed -/

@[expose] public section

namespace Silmaril.Logic.Hoare.Function.Example

/-- The entry does not record the Boolean ghost. -/
def overlap : Representation Bool Unit Unit Unit :=
  ⟨fun _ _ => True, fun _ _ _ _ => True⟩

def onlyTrue : Bool → Unit → Prop := fun b _ => b = true

theorem guarded : overlap.lowerPost (· = true) onlyTrue () () :=
  fun _ _ h => ⟨⟨(), trivial⟩, fun _ _ => h⟩

theorem unguarded_fails : ¬overlap.lowerPost (fun _ => True) onlyTrue () () :=
  fun h => Bool.noConfusion ((h false trivial trivial).2 () trivial)

/-- The machine emits an exit for which there is no interpretation. -/
def missing : Representation Unit Unit Unit Unit :=
  ⟨fun _ _ => True, fun _ _ _ _ => False⟩

theorem lost_exit :
    missing.liftPost (fun _ _ => True) () ≤ (fun _ => False) ∧
      ¬missing.accepts () (fun _ => True) () () :=
  ⟨fun _ ⟨_, _, _, _, bad⟩ => bad, fun ⟨⟨_, bad⟩, _⟩ => bad⟩

/-- Liberal safety permits nonprogress, even under a contract
rejecting every decodable exit. A trap fails even liberal safety. -/
theorem nonprogress_vs_trap (q : Unit → Prop) :
    Fragment.Behavior.spin.liberal q ∧ ¬Fragment.Behavior.spin.total q ∧
      ¬Fragment.Behavior.trap.liberal q := by
  simp [Fragment.Behavior.liberal, Fragment.Behavior.total]

end Silmaril.Logic.Hoare.Function.Example
