module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.RoundTrip.Defs

/-! # Proofs: the RTL polling tables -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.ObserveExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase.OneRequestExample (poll3G poll1G)

theorem rtl3_elaborate : elaborate rtl3 [N 9] Fin.elim0 = some poll3G := by
  have h : ∃ g, elaborate rtl3 [N 9] Fin.elim0 = some g ∧ g.entry = poll3G.entry ∧
      ∀ j, g.block j = poll3G.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j <;> rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  rw [hg]
  congr 1
  cases g
  exact (LambdaSSA.FiniteCFG.mk.injEq _ _ _ _).mpr ⟨he, funext hb⟩

theorem rtl1_elaborate : elaborate rtl1 [N 9] Fin.elim0 = some poll1G := by
  have h : ∃ g, elaborate rtl1 [N 9] Fin.elim0 = some g ∧ g.entry = poll1G.entry ∧
      ∀ j, g.block j = poll1G.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j; rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  rw [hg]
  congr 1
  cases g
  exact (LambdaSSA.FiniteCFG.mk.injEq _ _ _ _).mpr ⟨he, funext hb⟩

theorem rtl3_closed : CFG.Cyclic.RoundTrip.PacketClosed rtl3 := by
  unfold CFG.Cyclic.RoundTrip.PacketClosed CFG.Cyclic.RoundTrip.PacketClosedTable
  decide

theorem rtl1_closed : CFG.Cyclic.RoundTrip.PacketClosed rtl1 := by
  unfold CFG.Cyclic.RoundTrip.PacketClosed CFG.Cyclic.RoundTrip.PacketClosedTable
  decide

end Silmaril.Isotope.Bridge.NamedFlat.ObserveExample
