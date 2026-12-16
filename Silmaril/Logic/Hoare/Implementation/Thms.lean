module

public import Silmaril.Logic.Hoare.Implementation.Frame
import Silmaril.Proofs.Logic.Hoare.Implementation.Frame

public section

namespace Silmaril.Logic.Hoare.Implementation

open Fragment Silmaril.Logic.Hoare.Function Separation

universe u

/-- Extending both entry and exit by a preserved component covers
every input, even for nondeterministic computations. -/
theorem sim_carry {A : Type*} {B F : Type u} [Nonempty F] (s : A → Behavior B) :
    Simulation (saved A B F) s (carry s) :=
  Proofs.sim_carry s

theorem saved_accepts {A B F : Type*} (x : A × F) (y : B × F) (q : B → Prop) :
    (saved A B F).accepts x.1 q x y ↔ q y.1 ∧ y.2 = x.2 :=
  Proofs.saved_accepts x y q

variable {S T : Resource} {X Y : Type} {π : T.carrier → S.carrier} {ret : Y → X}
    {s : S.carrier → Behavior (X × S.carrier)} {t : T.carrier → Behavior (Y × T.carrier)}

/-- Move an already framed separating conjunction under either
fault/progress policy. The post can mention the original resource. -/
theorem Simulation.map_sep
    (h : Simulation (projected π (fun _ y b => b = Prod.map ret π y)) s t)
    (hp : Transport.PreservesSep S T π) (f n : Prop)
    (p frame : Set S.carrier) (q : S.carrier → X → Set S.carrier)
    (v : ∀ a ∈ S.sep p frame, (s a).all f n (fun b => b.2 ∈ S.sep (q a b.1) frame)) :
    ∀ x ∈ T.sep (π ⁻¹' p) (π ⁻¹' frame),
      (t x).all f n (fun y => y.2 ∈ T.sep (π ⁻¹' q (π x) (ret y.1)) (π ⁻¹' frame)) :=
  Proofs.map_sep h hp f n p frame q v

end Silmaril.Logic.Hoare.Implementation
