module
public import Silmaril.Wasm.V1.SOS.SequentialStart.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialStart.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution Silmaril.Wasm.V1.Validation

 theorem valid : ModuleValid sourceModule where
  types := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule, FuncTypeValid]
  imports := HostStart.valid.imports
  functions := by
    intro f hf
    simp only [sourceModule, List.mem_singleton] at hf
    subst f
    refine ⟨⟨[], []⟩, rfl, by simp [FuncTypeValid], ?_⟩
    exact .cons (.call (ft := ⟨[], []⟩) _ rfl) (.singleton (.call (ft := ⟨[], []⟩) _ rfl))
  tables := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule]
  memories := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule]
  globals := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule]
  elements := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule]
  data := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule]
  start := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule, StartValid, moduleContext, function, Idx.toNat]
  exports := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule]
  uniqueExports := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule]
  singleTable := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule, moduleContext]
  singleMemory := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule, moduleContext]

 theorem imports : ImportsMatch HostTransport.nativeStore sourceModule [.func ⟨0⟩] :=
  (HostStart.imports_iff _ _).mpr ⟨.host ⟨[], []⟩ (), rfl, rfl⟩

 theorem prepare_exact : prepare? HostTransport.nativeStore sourceModule [.func ⟨0⟩] = some prepared := by
  simp [prepare?, allocate?, sourceModule, CallerStart.sourceModule, HostStart.sourceModule,
    function, importedInstance, addresses, prepared, CallerStart.prepared, CallerStart.instanceFor, Idx.toNat]

 theorem bounds : Silmaril.Wasm.Lime1.Execution.InstantiationBounds HostTransport.limeStore sourceModule.toLime :=
  by
    constructor
    · exact CallerTransport.bounds.storeWF
    all_goals simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule, V1.Module.toLime,
      HostTransport.limeStore, HostTransport.nativeStore, Silmaril.Wasm.Execution.Runtime.Store.mapCode]

 abbrev nwrap (s : Store Unit) (code : List Admin) : Config Unit := nativeWrap s code

 theorem native_prefix (host : HostSemantics Unit) :
    Steps host (NoStart.initial prepared) (nwrap prepared.store [.invoke ⟨0⟩, .source (.call ⟨0⟩)]) := by
  have h₁ : Step host (NoStart.initial prepared)
      (nwrap prepared.store [.source (.call ⟨0⟩), .source (.call ⟨0⟩)]) := by
    simpa [NoStart.initial, prepared, function, nwrap, nativeWrap, CallerStart.outer, values, expression,
      CallerStart.prepared, HostTransport.nativeStore] using
      (Step.invokeWasm (host := host) prepared.store (CallerStart.outer HostTransport.nativeStore ⟨0⟩) ⟨1⟩
        ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) function [] rfl rfl (by decide))
  have h₂ : Step host (nwrap prepared.store [.source (.call ⟨0⟩), .source (.call ⟨0⟩)])
      (nwrap prepared.store [.invoke ⟨0⟩, .source (.call ⟨0⟩)]) :=
    .frame (.label (.context (.call _ _ ⟨0⟩ ⟨0⟩ rfl) [] [.source (.call ⟨0⟩)]) 0 []) 0 _
  exact (Relation.ReflTransGen.single h₁).trans (Relation.ReflTransGen.single h₂)

 theorem native_second_reached (host : HostSemantics Unit) (s : Store Unit)
    (hh : host () prepared.store [] (.returned s (.values []))) :
    Steps host (NoStart.initial prepared) (nwrap s [.invoke ⟨0⟩]) := by
  have h₁ : Step host (nwrap prepared.store [.invoke ⟨0⟩, .source (.call ⟨0⟩)])
      (nwrap s [.source (.call ⟨0⟩)]) :=
    .frame (.label (.context (.invokeHost _ _ _ ⟨0⟩ ⟨[], []⟩ () [] (.values []) rfl rfl hh)
      [] [.source (.call ⟨0⟩)]) 0 []) 0 _
  have h₂ : Step host (nwrap s [.source (.call ⟨0⟩)]) (nwrap s [.invoke ⟨0⟩]) :=
    .frame (.label (.call _ _ ⟨0⟩ ⟨0⟩ rfl) 0 []) 0 _
  exact (native_prefix host).trans ((Relation.ReflTransGen.single h₁).trans (Relation.ReflTransGen.single h₂))

 theorem native_two (host : HostSemantics Unit) (s t : Store Unit) (r : Result)
    (h₁ : host () prepared.store [] (.returned s (.values [])))
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ()))
    (h₂ : host () s [] (.returned t r)) (hv : CallerStart.VoidResult r) :
    Instantiation host HostTransport.nativeStore sourceModule [.func ⟨0⟩] t prepared.module r := by
  have hs : Step host (nwrap s [.invoke ⟨0⟩]) (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.labelResult t r)) :=
    .frame (.label (.invokeHost _ _ _ ⟨0⟩ ⟨[], []⟩ () [] r hf rfl h₂) 0 []) 0 _
  have hclean : Steps host (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.labelResult t r))
      (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.done t r)) := by
    cases r with
    | trap =>
      exact Relation.ReflTransGen.head (Step.frame (Step.pure _ _ (.labelTrap 0 [])) 0 _)
        (Relation.ReflTransGen.single (Step.pure _ _ (.frameTrap 0 _)))
    | values vs =>
      have hz : vs = [] := hv
      subst vs
      exact Relation.ReflTransGen.head (Step.frame (Step.pure _ _ (.labelDone 0 [] [])) 0 _)
        (Relation.ReflTransGen.single (Step.pure _ _ (.frameDone 0 _ [] rfl)))
  have he := (native_second_reached host s h₁).trans ((Relation.ReflTransGen.single hs).trans hclean)
  exact ⟨valid, imports, prepared, prepare_exact, rfl, he⟩

 theorem native_early_trap (host : HostSemantics Unit) (t : Store Unit)
    (hh : host () prepared.store [] (.returned t .trap)) :
    Instantiation host HostTransport.nativeStore sourceModule [.func ⟨0⟩] t prepared.module .trap := by
  have h₁ : Step host (nwrap prepared.store [.invoke ⟨0⟩, .source (.call ⟨0⟩)])
      (nwrap t [.trap, .source (.call ⟨0⟩)]) :=
    .frame (.label (.context (.invokeHost _ _ _ ⟨0⟩ ⟨[], []⟩ () [] .trap rfl rfl hh)
      [] [.source (.call ⟨0⟩)]) 0 []) 0 _
  have h₂ : Step host (nwrap t [.trap, .source (.call ⟨0⟩)]) (nwrap t [.trap]) :=
    .frame (.label (.pure _ _ (.trapTail _ [])) 0 []) 0 _
  have h₃ : Step host (nwrap t [.trap]) (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult t .trap)) :=
    .frame (.pure _ _ (.labelTrap 0 [])) 0 _
  have h₄ : Step host (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult t .trap))
      (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.done t .trap)) := .pure _ _ (.frameTrap 0 _)
  exact ⟨valid, imports, prepared, prepare_exact, rfl, (native_prefix host).trans
    ((Relation.ReflTransGen.single h₁).trans ((Relation.ReflTransGen.single h₂).trans
      ((Relation.ReflTransGen.single h₃).trans (Relation.ReflTransGen.single h₄))))⟩

 theorem native_first_divergence (host : HostSemantics Unit) (hh : host () prepared.store [] .diverged) :
    InstantiationDiverges host HostTransport.nativeStore sourceModule [.func ⟨0⟩] := by
  have hs : Step host (nwrap prepared.store [.invoke ⟨0⟩, .source (.call ⟨0⟩)])
      (nwrap prepared.store [.invoke ⟨0⟩, .source (.call ⟨0⟩)]) :=
    .frame (.label (.context (.invokeHostDiverges _ _ ⟨0⟩ ⟨[], []⟩ () [] rfl rfl hh)
      [] [.source (.call ⟨0⟩)]) 0 []) 0 _
  exact ⟨valid, imports, prepared, prepare_exact,
    InfiniteTrace.of_steps (native_prefix host) ⟨fun _ => _, rfl, fun _ => hs⟩⟩

 theorem native_second_divergence (host : HostSemantics Unit) (s : Store Unit)
    (h₁ : host () prepared.store [] (.returned s (.values [])))
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (h₂ : host () s [] .diverged) :
    InstantiationDiverges host HostTransport.nativeStore sourceModule [.func ⟨0⟩] := by
  have hs : Step host (nwrap s [.invoke ⟨0⟩]) (nwrap s [.invoke ⟨0⟩]) :=
    .frame (.label (.invokeHostDiverges _ _ ⟨0⟩ ⟨[], []⟩ () [] hf rfl h₂) 0 []) 0 _
  exact ⟨valid, imports, prepared, prepare_exact,
    InfiniteTrace.of_steps (native_second_reached host s h₁) ⟨fun _ => _, rfl, fun _ => hs⟩⟩
end Silmaril.Wasm.V1.SOS.SequentialStart.Proofs
