module

import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap.File
meta import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap.File
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Clients of unequal and reordered public schemes -/

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap
open Core
open scoped Shallow

example (isa : Bool) (δ : TyEnv 2) (b : Bool) (x : (δ 0).carrier) (y : (δ 1).carrier) :
    (exported isa 0).apply δ b x y = (exported isa 1).apply (fun j => δ j.rev) b y x := rfl

example (isa : Bool) (δ : TyEnv 2) :
    ¬ Nonempty (Implementation (origin isa true)) ∧ ¬ (group true _).Total (previous isa).runtime δ :=
  ⟨no_implementation isa, fun h => by
    have bad := (domain δ _ 0 false).mp (h ⟨0,false⟩)
    simp at bad⟩

-- The two solutions at false cannot be mixed by consulting a type
-- parameter of ping. The exported checkbit has no parameters.
example {D : TypeModel} (v : Model exports.fragment) (δ η : TyEnv 2) :
    table exports.instances v δ ⟨2,false⟩ = table exports.instances v η ⟨2,false⟩ := by
  have h := (realizes_iff exports _).mp ⟨v, rfl⟩
  exact congrFun (eq_of_heq (h 2 δ η (funext fun (j : Fin 0) => j.elim0))) false

private def client := lem_files% ["client.lem" =>
"import Probe
let invert (x : bool) = if x then false else true
assert left : Probe.ping false invert true false
assert right : Probe.pong false true invert true
assert value : Probe.pong false invert true
assert guard_value : Probe.checkbit false
"]

private def answers (isa : Bool) :=
  (Elaboration.linkAfter {} (development isa) client.val).toOption.map
    fun b => b.claims.map Elaboration.Claim.run

#guard answers false == some [true,false,true,false] && answers true == some [true,false,true,false]

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap
