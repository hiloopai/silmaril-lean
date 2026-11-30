module

public import Silmaril.SSA.SeaOfNodes.Diamond.Symbolic.Defs
import Silmaril.Proofs.SSA.SeaOfNodes.Diamond.Symbolic.Sound

public section

namespace Silmaril.SSA.SeaOfNodes.Diamond.Symbolic

open Silmaril.Semantics.TranslationCeiling (ObservationRefines SoundOn)

variable {Data : Type} {Op : Signature.{0, 0} Data}
variable {inputs : List (ValueSort Data)} {sigs : List (List (Ty Data))} {out : ValueSort Data}
variable {m : Model.{0, 0, 0} Op} {State : Type}

/-- A checked return is exactly the claimed edge and return at this valuation. -/
theorem check_eq_true_iff [DecidableEq (sortValue m.value out)]
    (g : Graph Op inputs sigs out) (p : Projection) (entry : Valuation m inputs)
    (returned : sortValue m.value out) :
    check m g p entry returned = true ↔ (path g p).Matches m entry returned :=
  decide_eq_true_iff

/-- A successful check gives a lower-bound observation for every initial ambient state. -/
theorem checked [DecidableEq (sortValue m.value out)]
    {g : Graph Op inputs sigs out} {p : Projection} {entry : Valuation m inputs}
    {returned : sortValue m.value out} (h : check m g p entry returned = true) (initial : State) :
    (g, (entry, initial), (returned, initial)) ∈ lowerBound m :=
  ⟨path g p, ⟨p, rfl⟩, (check_eq_true_iff g p entry returned).mp h, rfl⟩

/-- For every typed graph, valuation and state, a concretized symbolic path
witnesses a finite concrete return with the same value and final state. -/
theorem sound :
    lowerBound (inputs := inputs) (sigs := sigs) (out := out) (State := State) m ≤ executions m :=
  Proofs.sound

/-- An artifact relation that aligns concrete observations on a profile also
transports every witnessed path observation into that target ceiling. The
same admitted scenario supplies the source valuation and the target call. -/
theorem soundOn_transport {B : Type*}
    {P R : SetRel (Graph Op inputs sigs out) B}
    {ready : Graph Op inputs sigs out → B → Scenario m inputs State → Prop}
    {target : B → Scenario m inputs State → Set (Result m out State)}
    (aligned : SoundOn P (ObservationRefines ready (observations m (executions m)) target) R) :
    SoundOn P (ObservationRefines ready (observations m (lowerBound m)) target) R :=
  Proofs.soundOn_transport aligned

end Silmaril.SSA.SeaOfNodes.Diamond.Symbolic
