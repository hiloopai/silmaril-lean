module

public import Silmaril.Wasm.Game.HandleAccept.Wit.Stored.Endpoints.Core.Defs
public import Silmaril.Wasm.Component.Reference.Machine.Step.Defs

public section

namespace Silmaril.Proofs.Wasm.Game.HandleAccept.Wit.Stored.Endpoints.Core

open Silmaril.Wasm.Component Silmaril.Wasm.Component.Canon Silmaril.Wasm.Component.Engine
  Silmaril.Wasm.Component.Runtime Silmaril.Wasm.Game.HandleAccept.Wit.Stored.Endpoints.Core

theorem runLocal_steps {E : CoreEngine} {Value : Type} (program : P E Unit Value)
    (store updated : CStore E) (core finalCore : E.Store (CanonHost E))
    (value : Value) (finish : Value → P E Unit (Ret E))
    (ready : HostReady Unit) (dispatch : Call E → P E Unit (Ret E))
    (success : runLocalState program store core = (finalCore, updated, .ok value)) :
    ∃ labels, labels.all (· matches .tau) = true ∧
      Machine.Steps .deterministic ready dispatch
        { store, core, host := (), ctl := [.ofProg none (program >>= finish)] } labels
        { store := updated, core := finalCore, host := (), ctl := [.ofProg none (finish value)] } := by
  induction program generalizing store core with
  | pure result =>
    simp only [runLocalState, Prod.mk.injEq, Except.ok.injEq] at success
    obtain ⟨rfl, rfl, rfl⟩ := success
    exact ⟨[], rfl, .refl _⟩
  | op op next ih =>
    cases op <;> simp only [runLocalState] at success
    case get =>
      obtain ⟨labels, hTau, tail⟩ := ih store store core success
      exact ⟨.tau :: labels, hTau, .cons (.get rfl) tail⟩
    case modify update =>
      obtain ⟨labels, hTau, tail⟩ := ih () (update store) core success
      exact ⟨.tau :: labels, hTau, .cons (.modify rfl) tail⟩
    case readCore =>
      obtain ⟨labels, hTau, tail⟩ := ih (E.view core) store core success
      exact ⟨.tau :: labels, hTau, .cons (.readCore rfl) tail⟩
    case memWrite addr ptr bytes =>
      obtain ⟨labels, hTau, tail⟩ := ih () store ((E.memWrite? core addr ptr bytes).getD core) success
      exact ⟨.tau :: labels, hTau, .cons (.memWrite rfl) tail⟩
    case allocHost type host =>
      obtain ⟨labels, hTau, tail⟩ := ih () store (E.allocHost core type host).1 success
      exact ⟨.tau :: labels, hTau, .cons (.allocHost rfl) tail⟩
    case prepare md imports =>
      obtain ⟨labels, hTau, tail⟩ := ih () store (Machine.prepareCore core md imports) success
      exact ⟨.tau :: labels, hTau, .cons (.prepare rfl) tail⟩
    all_goals cases success

theorem runLocal_trap_steps {E : CoreEngine} {Value : Type} (program : P E Unit Value)
    (store updated : CStore E) (core finalCore : E.Store (CanonHost E))
    (reason : TrapReason) (finish : Value → P E Unit (Ret E))
    (ready : HostReady Unit) (dispatch : Call E → P E Unit (Ret E))
    (failure : runLocalState program store core = (finalCore, updated, .error (.trapped reason))) :
    ∃ labels, labels.all (· matches .tau) = true ∧
      Machine.Steps .deterministic ready dispatch
        { store, core, host := (), ctl := [.ofProg none (program >>= finish)] } (labels ++ [.trap reason])
        { store := Machine.StepDefs.lockdownSt updated, core := finalCore, host := (), ctl := [] } := by
  induction program generalizing store core with
  | pure result => cases failure
  | op op next ih =>
    cases op <;> simp only [runLocalState] at failure
    case get =>
      obtain ⟨labels, hTau, tail⟩ := ih store store core failure
      exact ⟨.tau :: labels, hTau, .cons (.get rfl) tail⟩
    case modify update =>
      obtain ⟨labels, hTau, tail⟩ := ih () (update store) core failure
      exact ⟨.tau :: labels, hTau, .cons (.modify rfl) tail⟩
    case readCore =>
      obtain ⟨labels, hTau, tail⟩ := ih (E.view core) store core failure
      exact ⟨.tau :: labels, hTau, .cons (.readCore rfl) tail⟩
    case memWrite addr ptr bytes =>
      obtain ⟨labels, hTau, tail⟩ := ih () store ((E.memWrite? core addr ptr bytes).getD core) failure
      exact ⟨.tau :: labels, hTau, .cons (.memWrite rfl) tail⟩
    case allocHost type host =>
      obtain ⟨labels, hTau, tail⟩ := ih () store (E.allocHost core type host).1 failure
      exact ⟨.tau :: labels, hTau, .cons (.allocHost rfl) tail⟩
    case prepare md imports =>
      obtain ⟨labels, hTau, tail⟩ := ih () store (Machine.prepareCore core md imports) failure
      exact ⟨.tau :: labels, hTau, .cons (.prepare rfl) tail⟩
    case trap localReason =>
      cases failure
      exact ⟨[], rfl, .cons (.trap rfl) (.refl _)⟩
    all_goals cases failure

end Silmaril.Proofs.Wasm.Game.HandleAccept.Wit.Stored.Endpoints.Core
