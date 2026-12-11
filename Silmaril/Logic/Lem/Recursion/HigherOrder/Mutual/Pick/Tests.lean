module

import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick.File
meta import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick.File
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Instantiate two exports with the same scheme in a later file -/

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick
open scoped Shallow

-- A matching scheme cannot license the wrong member.
example (isa : Bool) :
    (read? (previous isa) (scope isa false) ps xs sig 0 (pair false 1)
      (Elaboration.synth (previous isa) (scope isa false).visible ps 32)).isNone := by
  cases isa <;> lem_rfl

-- Substitution under a binder recovers the saturated call to
-- member 1, at its own parameters.
open Core in
example {D : TypeModel} {F : Fragment} (M : Model F) (δ : TyEnv 1)
    (data : Hom Data.fragment F) (hd : M.reduct data = Data.model) :
    step (S := sig) (fun _ => .lam (.app (.var 2) (.var 0))) M δ =
      (Group.mk (S := sig) fun _ => .plain (.tail 1 (.var 0))).step (m := Id) M :=
  saturated _ M δ data hd _ fun _ =>
    .ordinary (Reifies.tail (F := F) (S := sig) (Γ := one .bool) 1 (.var 0))

private def client := lem_files% ["client.lem" =>
  "import Pick
   let yes (b : bool) = b
   let no (b : bool) = false
   assert first : Pick.first false true false
   assert second : Pick.second true true false
   assert at_function : Pick.second false yes no true"]

private def answers (isa : Bool) :=
  (Elaboration.linkAfter {} (development isa) client.val).toOption.map
    fun b => b.claims.map Elaboration.Claim.run

#guard answers false == some [true, false, true]
#guard answers true == some [true, false, true]

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick
