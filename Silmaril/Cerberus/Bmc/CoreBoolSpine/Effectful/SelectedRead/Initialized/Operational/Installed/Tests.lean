module

import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Thms
import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Thms

namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Tests

open Core Core.Dynamics Core.MemoryTrace

private def neg : Signed := ⟨-3, by unfold Mem.Concrete.IntRange; decide⟩

-- The driver and main perform separate writes. The read at allocation 1
-- returns main's negative integer under the installed return frame.
example : ∃ s ls m ρ, Dynamics.initial (file neg true) = .ok (s, ls) ∧
    Run (file neg true) ls s ["Create", "Store", "Create", "Store", "Load"]
      ⟨.value (.loaded (.specified (.integer (-3)))),
        .annotations [⟨none, [], false, 281474976710644, 4⟩] :: stack neg true,
        {m with lastUsed := some 1}⟩ ∧
    Slot (profile neg) m ∧ (profile neg).atInput (-3) true ρ ∧
    ∃ hr : @WitnessSmt.InRange 2 ρ, (WitnessSmt.decode ρ hr).rf 1 = 0 := by
  obtain ⟨s, ls, _, m, h⟩ := execute neg true
  obtain ⟨ρ, hm, hr, out⟩ := h.model
  exact ⟨s, ls, m, ρ, h.initial, h.whole, h.slot, hm, hr, (out.selected rfl).1⟩

-- The same setup occurs on false. Only the conditional is silent.
example : ∃ s ls env m, Dynamics.initial (file neg false) = .ok (s, ls) ∧
    Run (file neg false) ls s ["Create", "Store", "Create", "Store"]
      ⟨.effectExpr (erased (profile neg)) env, stack neg false, m⟩ ∧
    Run (file neg false) ls ⟨.effectExpr (erased (profile neg)) env, stack neg false, m⟩ []
      ⟨.value (.loaded (.unspecified intTy)), stack neg false, m⟩ := by
  obtain ⟨s, ls, env, m, h⟩ := execute neg false
  exact ⟨s, ls, env, m, h.initial, h.setup, h.body⟩

-- A different caller can supply an exclusion token. Preserve its entire tail.
example (p : Profile Unit) (f : Program) (ls : Labels) (env : Env) (k : List Frame)
    (m : Mem.Concrete.State) (slot : Slot p m) (hf : env.lookup p.flag = some (boolean true))
    (hp : env.lookup p.ptr = some (.object (.pointer (.allocated p.input.allocation p.input.base.index)))) :
    Run f ls ⟨.effectExpr (erased p) env, .excluded 7 :: k, m⟩ ["Load"]
      ⟨.value (.loaded (.specified (.integer p.input.specifiedInteger))),
        .annotations [⟨some 7, [], false, p.input.base.index, 4⟩] :: .excluded 7 :: k,
        {m with lastUsed := some p.input.allocation}⟩ :=
  runWith p f ls m env (.excluded 7 :: k) true hf (fun _ => ⟨hp, slot⟩)

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Tests
