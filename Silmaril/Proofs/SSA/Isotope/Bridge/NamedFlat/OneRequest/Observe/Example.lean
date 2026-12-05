module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.RoundTrip.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.ExampleValid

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

open LambdaSSA.Acyclic.FlatLetCase (env₀)
open LambdaSSA.Acyclic.FlatLetCase.RunExample (PollOp)
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

/-- **The actual RTL runs of `rtl3` and `rtl1` have equal typed weak
observations** under every total choice, from any register stores. -/
theorem rtl3_rtl1_choiceObs_proof (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch)
    (store store' : ULift.{1} Nat → Value (ULift.{1} (RAtom Unit PollOp))) :
    choiceObs false ch rtl3 [N 9] store (packedExitType (List.ofFn (fun _ : Fin 1 => (Ty.unit : Ty Unit)))) =
      choiceObs false ch rtl1 [N 9] store' (packedExitType (List.ofFn (fun _ : Fin 1 => (Ty.unit : Ty Unit)))) := by
  unfold choiceObs
  rw [choiceRun_eq' ch rtl3 [N 9] rtl3_elaborate rtl3_closed store
      (encEnv (env₀ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) BoundCtx.nil)),
    choiceRun_eq' ch rtl1 [N 9] rtl1_elaborate rtl1_closed store'
      (encEnv (env₀ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) BoundCtx.nil))]
  exact LambdaSSA.Acyclic.FlatLetCase.OneRequestExample.poll3_poll1_region_obs ch htot

end Silmaril.Isotope.Bridge.NamedFlat.ObserveExample
