module

public import Silmaril.Logic.Hoare.Implementation.Simulation

/-! # Correctness of an individual implementation, with no global selector -/

public section

namespace Silmaril.Logic.Hoare.Implementation

open Typed Fragment Silmaril.Logic.Hoare.Function

variable {P D : Program} {M : Execution P} {N : Execution D}
  {i : P.Input} {o : P.Output} {j : D.Input} {k : D.Output}
  {c : P.Code i o} {d : D.Code j k}
  {p : Set (M.Input i)} {q : M.Input i → M.Exit i o → Prop}

theorem Execution.total_iff :
    TotalCorrectness M.logic p c q ↔ ∀ a ∈ p, (M.eval c a).total (q a) :=
  ⟨fun h a ha => (Behavior.total_iff _ _).mpr ⟨h.1 a ha, h.2 a ha⟩,
    fun h => ⟨fun a ha => ((Behavior.total_iff _ _).mp (h a ha)).1,
      fun a ha => ((Behavior.total_iff _ _).mp (h a ha)).2⟩⟩

theorem Execution.total_has_exit (h : TotalCorrectness M.logic p c q) {a : M.Input i} (ha : a ∈ p) :
    ∃ b, Representation.exits (M.eval c) a b ∧ q a b :=
  Behavior.total_has_exit _ (Execution.total_iff.mp h a ha)

namespace Simulation

variable {R : Representation (M.Input i) (M.Exit i o) (N.Input j) (N.Exit j k)}
  (h : Simulation R (M.eval c) (N.eval d))

include h

theorem mapPartial (v : PartialCorrectness M.logic p c q) :
    PartialCorrectness N.logic {x | R.lowerPre (· ∈ p) x} d (R.lowerPost (· ∈ p) q) :=
  h.map_all False True (· ∈ p) q v

theorem mapMust (v : M.logic.must p c) : N.logic.must {x | R.lowerPre (· ∈ p) x} d :=
  fun x hx => Behavior.all_mono _ _ _ (fun _ _ => trivial)
    (h.map_all True False (· ∈ p) (fun _ _ => True) v x hx)

theorem mapTotal (v : TotalCorrectness M.logic p c q) :
    TotalCorrectness N.logic {x | R.lowerPre (· ∈ p) x} d (R.lowerPost (· ∈ p) q) :=
  ⟨h.mapPartial v.1, h.mapMust v.2⟩

variable {f : M.Input i → M.Exit i o → Prop} {g : N.Input j → N.Exit j k → Prop}

theorem framedPartial (hf : PreservesFrame R f g)
    (v : PartialCorrectness M.logic p c (fun a b => q a b ∧ f a b)) :
    PartialCorrectness N.logic {x | R.lowerPre (· ∈ p) x} d
      (fun x y => R.lowerPost (· ∈ p) q x y ∧ g x y) :=
  fun x hx => Behavior.all_mono _ _ _ (fun _ hy => hf.lowerPost hx hy) (h.mapPartial v x hx)

theorem framedTotal (hf : PreservesFrame R f g)
    (v : TotalCorrectness M.logic p c (fun a b => q a b ∧ f a b)) :
    TotalCorrectness N.logic {x | R.lowerPre (· ∈ p) x} d
      (fun x y => R.lowerPost (· ∈ p) q x y ∧ g x y) :=
  ⟨h.framedPartial hf v.1, h.mapMust v.2⟩

end Simulation
end Silmaril.Logic.Hoare.Implementation
