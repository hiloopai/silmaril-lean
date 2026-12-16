module

public import Silmaril.Logic.Hoare.Implementation.Rules
public import Silmaril.Logic.Hoare.Implementation.Selection
public import Silmaril.Logic.Hoare.Transport.Pullback

/-! # Refinements from uniform code selection -/

@[expose] public section

namespace Silmaril.Logic.Hoare.Implementation

open Typed Fragment Silmaril.Logic.Hoare.Function

/-- A concrete input identifies the source input. The output relation
can reject a malformed return or give a set of possible decodings. -/
def projected {A B X Y : Type*} (π : X → A) (decode : X → Y → B → Prop) :
    Representation A B X Y :=
  ⟨fun a x => π x = a, fun _ => decode⟩

variable {P D : Program} (M : Execution P) (N : Execution D)
  (pick : Selection P D)
  (π : ∀ {i}, N.Input (pick.input i) → M.Input i)
  (decode : ∀ {i o}, N.Input (pick.input i) → N.Exit (pick.input i) (pick.output o) → M.Exit i o → Prop)

/-- The simulation supplies both safety and progress. A unique
source input lets the post map omit the precondition guard. -/
def ofSelector (h : ∀ {i o} (c : P.Code i o),
    Simulation (projected (@π i) (@decode i o)) (M.eval c) (N.eval (pick.code c))) :
    Transport.Refinement M.logic N.logic :=
  (Transport.pullback M.model N.model pick.input pick.output pick.code π
    (fun q x y => (projected π decode).accepts (π x) (q (π x)) x y)
    (fun le x y => Representation.accepts_mono _ (le (π x)) x y)).refine
    (fun {_ _ p c q} v x hx =>
      ((projected π decode).all_lower_iff _ _ _ _ _).mp
        ((h c).map_all False True (· ∈ (show Set _ from p)) q v) (π x) hx x rfl)
    (fun {_ _ _ c _} v x hx => (h c).mapMust v.must x ⟨π x, rfl, hx⟩)

end Silmaril.Logic.Hoare.Implementation
