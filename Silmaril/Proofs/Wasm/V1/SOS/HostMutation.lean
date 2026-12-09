module
public import Silmaril.Wasm.V1.SOS.HostMutation.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.HostMutation.Proofs
open Silmaril.Wasm.Execution.Core

 theorem allocated_wf : Silmaril.Wasm.Lime1.Execution.StoreWF
    (CallerTransport.prepared.store.mapCode V1.Func.toLime) := by
  constructor
  · intro i t m c hf
    rcases i with _ | (_ | i) <;>
      simp_all [CallerTransport.prepared, CallerStart.prepared, HostTransport.nativeStore,
        Silmaril.Wasm.Execution.Runtime.Store.mapCode, Silmaril.Wasm.Execution.Runtime.FuncInst.mapCode,
        Silmaril.Wasm.Lime1.Execution.ModWF, CallerStart.instanceFor]
    rcases hf with ⟨rfl, rfl, rfl⟩
    simp
  · simp [CallerTransport.prepared, CallerStart.prepared, HostTransport.nativeStore,
      Silmaril.Wasm.Execution.Runtime.Store.mapCode]

 theorem wf (s : Silmaril.Wasm.Lime1.Execution.Store Unit)
    (h : Silmaril.Wasm.Lime1.Execution.StoreWF s) : Silmaril.Wasm.Lime1.Execution.StoreWF (change s) := h

 theorem frontier (s : Silmaril.Wasm.Lime1.Execution.Store Unit) :
    Silmaril.Wasm.Lime1.Execution.StoreExt s (change s) := Silmaril.ListExt.refl _ _

 theorem erase_change {H : Type} (s : Store H) :
    Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase (coreChange s) =
      coreChange (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase s) := rfl

 theorem change_square {H : Type} (s : Silmaril.Wasm.Lime1.Execution.Store H) :
    (change s).toCore = coreChange s.toCore := rfl

 theorem lime_compatible (A D : Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime
      (runtimeHost A D) (runtimeHost A D) := by
  intro h s args out ho
  cases out with
  | returned t r => rcases ho with ⟨ha, rfl, rfl, hA⟩; exact ⟨ha, rfl, rfl, hA⟩
  | diverged => exact ho

 theorem core_compatible (A D : Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost A D) (coreHost A D) := by
  constructor
  · intro h s args t r ho hwf
    rcases ho with ⟨_, rfl, _, _⟩
    exact ⟨wf s hwf, frontier s⟩
  · intro h s args out sc ho hs
    cases out with
    | returned t r =>
      rcases ho with ⟨ha, rfl, rfl, hA⟩
      subst args
      refine ⟨.returned (coreChange sc) .trap, ⟨rfl, rfl, rfl, hA⟩, ?_, rfl⟩
      change Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase (coreChange sc) = (change s).toCore
      rw [erase_change, hs, change_square]
    | diverged =>
      rcases ho with ⟨ha, hd⟩
      subst args
      exact ⟨.diverged, ⟨rfl, hd⟩, trivial⟩

 theorem native_iff (A D : Prop) :
    V1.Execution.Instantiation (runtimeHost A D) HostTransport.nativeStore CallerStart.sourceModule [.func ⟨0⟩]
      after (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) .trap ↔ A := by
  rw [CallerStart.instantiation_iff (runtimeHost A D) HostTransport.nativeStore after ⟨0⟩ () rfl]
  simp [runtimeHost, after, CallerTransport.prepared, CallerStart.VoidResult]

 theorem transported (A D : Prop) (hA : A) :
    ∃ c d, Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
      Entry.Finishes .spec (coreHost A D) c d .trap ∧
      Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase d.store = (after.mapCode V1.Func.toLime).toCore := by
  have hi := (native_iff A D).mpr hA
  obtain ⟨c, d, hc, hs, ho, ht, _⟩ := (hi.toLime (lime_compatible A D)).toCore
    (core_compatible A D) CallerTransport.bounds
  exact ⟨c, d, hc, ⟨hs, ho⟩, ht⟩

 theorem projection_erase {H : Type} (s : Store H) :
    projection (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase s) = projection s := by
  simp only [projection, Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase, List.map_map]
  apply List.map_congr_left
  intro g _
  cases h : g.value <;> simp [Silmaril.Wasm.Lime1.Execution.ToCore.GlobalInst.erase, h]

 theorem projected (A D : Prop) (hA : A) :
    ∃ c d, Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
      Entry.Finishes .spec (coreHost A D) c d .trap ∧
      projection d.store = [(.var, global.value.toCore)] ∧ d.store.funcs.length = 2 := by
  obtain ⟨c, d, hi, hf, he⟩ := transported A D hA
  have hp := congrArg projection he
  rw [projection_erase] at hp
  have hn := congrArg (fun s : Store Unit => s.funcs.length) he
  have hn' : d.store.funcs.length = 2 := by
    simpa [Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase, List.length_map,
      after, change, CallerTransport.prepared, CallerStart.prepared, HostTransport.nativeStore,
      Silmaril.Wasm.Execution.Runtime.Store.toCore, Silmaril.Wasm.Execution.Runtime.Store.mapCode] using hn
  exact ⟨c, d, hi, hf, hp, hn'⟩

 theorem no_reply_host (A D : Prop) (hn : ¬ A) : coreHost A D = HostTransport.coreHost (fun _ => False) D := by
  funext fn s args out
  cases out <;> simp [coreHost, HostTransport.coreHost, hn]

 theorem finite_requires_reply (A D : Prop) {d : Config Unit} {res : Result}
    (h : Entry.Finishes .spec (coreHost A D) CallerTransport.entry d res) : A := by
  by_contra hn
  rw [no_reply_host A D hn] at h
  obtain ⟨r, hr, _⟩ := (CallerTransport.result_iff (fun _ => False) D res).mp ⟨d, h⟩
  exact hr

 theorem native_reflection (A D : Prop) :
    (∃ d, Entry.Finishes .spec (coreHost A D) CallerTransport.entry d .trap) ↔
      V1.Execution.Instantiation (runtimeHost A D) HostTransport.nativeStore CallerStart.sourceModule [.func ⟨0⟩]
        after (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) .trap := by
  rw [native_iff]
  constructor
  · rintro ⟨d, h⟩; exact finite_requires_reply A D h
  · intro ha
    obtain ⟨c, d, hc, hf, _⟩ := transported A D ha
    exact ⟨d, CallerTransport.instantiate_inv hc ▸ hf⟩

 theorem transported_divergence (A D : Prop) (hd : D) :
    ∃ c, Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
      Diverges .spec (coreHost A D) c := by
  have hi := (CallerStart.instantiation_diverges_iff (runtimeHost A D) HostTransport.nativeStore ⟨0⟩ () rfl).mpr ⟨rfl, hd⟩
  exact (V1.Execution.instantiationDiverges_toLime (lime_compatible A D) hi).toCore
    (core_compatible A D) CallerTransport.bounds

 theorem global_typed {H : Type} (s : Store H) : ValOk s global.toCore.value global.toCore.type.type := .num _

 theorem mutated_wf : Silmaril.Wasm.Lime1.Execution.StoreWF (after.mapCode V1.Func.toLime) :=
  wf _ allocated_wf

 theorem actual_frontier : Silmaril.Wasm.Lime1.Execution.StoreExt
    (CallerTransport.prepared.store.mapCode V1.Func.toLime) (after.mapCode V1.Func.toLime) := frontier _

 theorem core_return_iff (A D : Prop) (s t : Store Unit) (r : Result) :
    coreHost A D () s [] (.returned t r) ↔ t = coreChange s ∧ r = .trap ∧ A := by simp [coreHost]

 theorem native_return_iff (A D : Prop) (s t : V1.Execution.Store Unit) (r : Silmaril.Wasm.Execution.Runtime.Result) :
    runtimeHost A D () s [] (.returned t r) ↔ t = change s ∧ r = .trap ∧ A := by simp [runtimeHost]

 theorem instantiated_native_reflection (A D : Prop) {c : Config Unit}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c) :
    (∃ d, Entry.Finishes .spec (coreHost A D) c d .trap) ↔
      V1.Execution.Instantiation (runtimeHost A D) HostTransport.nativeStore CallerStart.sourceModule [.func ⟨0⟩]
        after (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) .trap := by
  rw [CallerTransport.instantiate_inv hc]
  exact native_reflection A D

 theorem public_result (A D : Prop) (ha : A) :
    ∃ c d, Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
      Entry.Finishes .spec (coreHost A D) c d .trap ∧
      Behaviour.traps ∈ behavioursOf .spec (coreHost A D) c ∧
      projection d.store = [(.var, global.value.toCore)] ∧ d.store.funcs.length = 2 := by
  obtain ⟨c, d, hc, hf, hp⟩ := projected A D ha
  exact ⟨c, d, hc, hf, mem_behavioursOf hf.1 hf.2, hp⟩

 theorem no_reply_behaviours (D : Prop) {c : Config Unit}
    (hc : Instantiate .spec (coreHost False D) HostTransport.coreStore CallerTransport.source [.func 0] c) :
    behavioursOf .spec (coreHost False D) c = {b | b = Behaviour.diverges ∧ D} := by
  rw [CallerTransport.instantiate_inv hc, no_reply_host False D id]
  ext b
  simp [CallerTransport.behaviour_iff]

 theorem no_response_blocked : ∀ d, ¬ Step .spec (coreHost False False) (CallerTransport.config .host) d := by
  rw [no_reply_host False False id]
  exact (CallerTransport.host_blocked_iff _ _).mpr ⟨fun _ => id, id⟩

 theorem divergence_self_step (A D : Prop) (hd : D) :
    Step .spec (coreHost A D) (CallerTransport.config .host) (CallerTransport.config .host) :=
  .ctxtFrame (.ctxtLabel (.callRefHostDiv (vs := []) (ps := .nil) (rs := .nil)
    (fi := HostTransport.hostFunction) (by trivial) rfl
    (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl ⟨rfl, hd⟩))

 theorem mutation_nontrivial {s : Store Unit} (hp : projection s = [(.var, global.value.toCore)]) :
    s ≠ CallerTransport.store := by
  intro he
  subst s
  change [] = _ :: _ at hp
  cases hp

 theorem host_reached (A D : Prop) :
    Steps .spec (coreHost A D) CallerTransport.entry (CallerTransport.config .host) := by
  let fi : FuncInst Unit := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) CallerStart.function.toLime)
  have h₁ : Step .spec (coreHost A D) CallerTransport.entry (CallerTransport.config .invoke) :=
    .call (a := 1) (fi := fi) rfl rfl
  have h₂ : Step .spec (coreHost A D) (CallerTransport.config .invoke) (CallerTransport.config .call) :=
    .callRefFunc (vs := []) (ps := .nil) (rs := .nil) (fi := fi) (code := CallerStart.function.toLime.toCore)
      (by trivial) rfl (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl
  have h₃ : Step .spec (coreHost A D) (CallerTransport.config .call) (CallerTransport.config .host) :=
    .ctxtFrame (.ctxtLabel (.call (a := 0) (fi := HostTransport.hostFunction) rfl rfl))
  exact (Relation.ReflTransGen.single h₁).trans
    ((Relation.ReflTransGen.single h₂).trans (Relation.ReflTransGen.single h₃))
end Silmaril.Wasm.V1.SOS.HostMutation.Proofs
