module

import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay.File
import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick.Thms
meta import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay.File
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Import the supplied functions and retain the domain of saturated calls -/

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay
open Core
open scoped Shallow

example (isa : Bool) : ∃ x : Reconstruction.Whole.BatchTree (Supplied.profile (Flip.target isa))
    (Flip.target isa) carry.val (Reconstruction.eraseBuild (development isa .carry)),
    x.Matches (Supplied.alignment (Flip.target isa)) := reconstructed isa .carry

example (isa : Bool) : ∃ x : Reconstruction.Whole.BatchTree (Supplied.profile (Flip.target isa))
    (Flip.target isa) guardbit.val (Reconstruction.eraseBuild (development isa .guardbit)),
    x.Matches (Supplied.alignment (Flip.target isa)) := reconstructed isa .guardbit

-- At this instance the extensional solution exists, but the call
-- on false never returns. The unique table preserves the true inputs.
private def unitParam : TyEnv 1 := fun _ => ⟨Unit, ()⟩

example (isa : Bool) :
    Nonempty (Solution (Pick.origin isa true).bodies (Pick.previous isa).runtime unitParam) ∧
      ¬ (Pick.group _ true).Total (Pick.previous isa).runtime unitParam :=
  ⟨(Pick.cyclic_solution_iff isa (Pick.start isa).runtime unitParam rfl rfl).mpr (inferInstanceAs (Subsingleton Unit)),
    fun h => Bool.false_ne_true ((Pick.domain unitParam _ 0 false).mp (h ⟨0,false⟩))⟩

example (isa : Bool) (v : Solution (Pick.origin isa true).bodies (Pick.previous isa).runtime unitParam)
    (i : Fin 2) (b : Bool) :
    v.eval ⟨i,b⟩ ∈ (Pick.group _ true).denote (Pick.previous isa).runtime unitParam ⟨i,b⟩ ↔ b = true := by
  erw [v.graph_iff (Pick.agreement isa true (Pick.start isa).runtime unitParam rfl rfl),
    Pick.domain]
  exact and_iff_left rfl

private def carryClient := lem_files% ["client.lem" =>
  "import Probe
   let ident (b : bool) = b
   assert value : Probe.carry true false
   assert other : Probe.carry false true
   assert function_value : Probe.carry ident false true"]

private def guardClient := lem_files% ["client.lem" =>
  "import Probe
   assert before : Probe.guardbit false
   assert after : Probe.guardbit true"]

private def answers (isa : Bool) (e : Example) (ss : List Surface.File) :=
  (Elaboration.linkAfter {} (development isa e) ss).toOption.map
    fun b => b.claims.map Elaboration.Claim.run

#guard [false, true].all fun isa =>
  answers isa .carry carryClient.val == some [true, false, true] &&
  answers isa .guardbit guardClient.val == some [false, false]

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay
