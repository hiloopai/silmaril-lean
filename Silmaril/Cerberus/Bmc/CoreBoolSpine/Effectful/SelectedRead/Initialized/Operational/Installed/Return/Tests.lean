module

import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Return.Thms

namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Return.Tests

open Core Core.Dynamics

private def neg : Signed := ⟨-3, by unfold Mem.Concrete.IntRange; decide⟩
private def read : Access := ⟨none, [], false, 281474976710644, 4⟩
private def errno : Access := ⟨none, [], true, 281474976710648, 4⟩
private def specified : Val := .loaded (.specified (.integer (-3)))
private def unspecified : Val := .loaded (.unspecified intTy)

-- The read survives the return, then precedes the errno write in the
-- combined frame. The matching model still selects the initializer.
example : ∃ s ls env m, Completion neg true s ls env m ∧
    (let f := file neg true
     let mem := {m with lastUsed := some 1}
     let result : State := ⟨.value specified, .annotations [read] :: stack neg true, mem⟩
     let caller : State := ⟨.value specified, [.annotations [read], .annotations [errno]], mem⟩
     let merged : State := ⟨.value specified, [.annotations [read, errno]], mem⟩
     let stop : State := ⟨.halt (.defined specified), [], mem⟩
     Step f ls result .tau caller ∧ Step f ls caller .tau merged ∧
     Step f ls merged (.terminal (.defined specified)) stop ∧
     (lts f ls).MTr result [.tau, .tau, .terminal (.defined specified)] stop ∧
     MemoryTrace.Run f ls s ["Create", "Store", "Create", "Store", "Load"] stop) ∧
    ∃ ρ, (profile neg).atInput (-3) true ρ ∧
      ∃ hr : @WitnessSmt.InRange 2 ρ, (WitnessSmt.decode ρ hr).rf 1 = 0 := by
  obtain ⟨s, ls, env, m, h⟩ := complete neg true
  obtain ⟨ρ, hm, hr, out⟩ := h.model
  exact ⟨s, ls, env, m, h, ⟨h.pop, h.merge, h.terminal, h.tail, h.run⟩,
    ρ, hm, hr, (out.selected rfl).1⟩

-- No access merge or extra main return occurs. The terminal label carries
-- the literal unspecified value with unchanged memory.
example : ∃ s ls env m, Completion neg false s ls env m ∧
    (let f := file neg false
     let result : State := ⟨.value unspecified, stack neg false, m⟩
     let caller : State := ⟨.value unspecified, [.annotations [errno]], m⟩
     let stop : State := ⟨.halt (.defined unspecified), [], m⟩
     Step f ls result .tau caller ∧ Step f ls caller (.terminal (.defined unspecified)) stop ∧
     (lts f ls).MTr result [.tau, .terminal (.defined unspecified)] stop ∧
     MemoryTrace.Run f ls s ["Create", "Store", "Create", "Store"] stop) := by
  obtain ⟨s, ls, env, m, h⟩ := complete neg false
  exact ⟨s, ls, env, m, h, h.pop, h.terminal, h.tail, h.run⟩

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Return.Tests
