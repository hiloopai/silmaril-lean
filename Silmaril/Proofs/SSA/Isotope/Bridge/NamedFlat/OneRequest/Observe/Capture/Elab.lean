module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Capture.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.RoundTrip.Defs

/-! # Proofs: elaboration of the capture tables -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.CaptureExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

theorem rtlA_elaborate : elaborate rtlA [N 9] ![N 7] = some flatA := by
  have h : ∃ g, elaborate rtlA [N 9] ![N 7] = some g ∧ g.entry = flatA.entry ∧ ∀ j, g.block j = flatA.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j; rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  rw [hg]
  congr 1
  cases g
  exact (LambdaSSA.FiniteCFG.mk.injEq _ _ _ _).mpr ⟨he, funext hb⟩

theorem rtlB_elaborate : elaborate rtlB [N 9] ![N 7] = some flatB := by
  have h : ∃ g, elaborate rtlB [N 9] ![N 7] = some g ∧ g.entry = flatB.entry ∧ ∀ j, g.block j = flatB.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j <;> rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  rw [hg]
  congr 1
  cases g
  exact (LambdaSSA.FiniteCFG.mk.injEq _ _ _ _).mpr ⟨he, funext hb⟩

theorem rtlA_closed : CFG.Cyclic.RoundTrip.PacketClosed rtlA := by
  unfold CFG.Cyclic.RoundTrip.PacketClosed CFG.Cyclic.RoundTrip.PacketClosedTable
  decide

theorem rtlB_closed : CFG.Cyclic.RoundTrip.PacketClosed rtlB := by
  unfold CFG.Cyclic.RoundTrip.PacketClosed CFG.Cyclic.RoundTrip.PacketClosedTable
  decide

theorem rtlA_oneRequest : rtlA.oneRequestBlocks = true := rfl

theorem rtlB_oneRequest : rtlB.oneRequestBlocks = true := rfl

end Silmaril.Isotope.Bridge.NamedFlat.CaptureExample
