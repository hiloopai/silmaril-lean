module
public import Silmaril.Wasm.V1.SOS.SequentialRaw.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialRaw.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution

 theorem void_append (p : Values) (r : NativeResult) :
    CallerStart.VoidResult (appendResult p r) ↔ r = .trap ∨ (p = [] ∧ r = .values []) := by
  cases r <;> simp [appendResult, CallerStart.VoidResult]

 theorem native_second_reached (host : HostSemantics Unit) (p : Values) (s : Store Unit)
    (hh : host () prepared.store [] (.returned s (.values p))) :
    Steps host (NoStart.initial prepared) (nativeWrap s (values p ++ [.invoke ⟨0⟩])) := by
  have h₁ : Step host (nativeWrap prepared.store [.invoke ⟨0⟩, .source (.call ⟨0⟩)])
      (nativeWrap s (values p ++ [.source (.call ⟨0⟩)])) :=
    .frame (.label (.context (.invokeHost _ _ _ ⟨0⟩ ⟨[], []⟩ () [] (.values p) rfl rfl hh)
      [] [.source (.call ⟨0⟩)]) 0 []) 0 _
  have h₂ : Step host (nativeWrap s (values p ++ [.source (.call ⟨0⟩)]))
      (nativeWrap s (values p ++ [.invoke ⟨0⟩])) :=
    by simpa only [nativeWrap, SequentialStart.nativeWrap, List.append_nil] using
      (Step.frame (Step.label (Step.context (Step.call s (CallerStart.outer HostTransport.nativeStore ⟨0⟩)
        ⟨0⟩ ⟨0⟩ rfl) p []) 0 []) 0 (CallerStart.outer HostTransport.nativeStore ⟨0⟩))
  exact (SequentialStart.native_prefix host).trans
    ((Relation.ReflTransGen.single h₁).trans (Relation.ReflTransGen.single h₂))

 theorem native_raw_two (host : HostSemantics Unit) (p : Values) (s t : Store Unit) (r : NativeResult)
    (h₁ : host () prepared.store [] (.returned s (.values p)))
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (h₂ : host () s [] (.returned t r)) :
    Steps host (NoStart.initial prepared)
      (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult t (appendResult p r))) := by
  have hh : Step host (nativeWrap s (values p ++ [.invoke ⟨0⟩]))
      (nativeWrap t (values p ++ result r)) :=
    by simpa only [nativeWrap, SequentialStart.nativeWrap, values, List.map_nil, List.append_nil, List.nil_append] using
      (Step.frame (Step.label (Step.context (Step.invokeHost s t (CallerStart.outer HostTransport.nativeStore ⟨0⟩)
        ⟨0⟩ ⟨[], []⟩ () [] r hf rfl h₂) p []) 0 []) 0 (CallerStart.outer HostTransport.nativeStore ⟨0⟩))
  have hs := (native_second_reached host p s h₁).trans (Relation.ReflTransGen.single hh)
  cases r with
  | values q =>
    have hl : Step host (nativeWrap t (values p ++ result (.values q)))
        (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult t (.values (p ++ q)))) := by
      simpa [nativeWrap, SequentialStart.nativeWrap, CallerStart.config, values, result, List.map_append] using
        (Step.frame (Step.pure (host := host) t (CallerStart.outer HostTransport.nativeStore ⟨0⟩)
          (.labelDone 0 [] (p ++ q))) 0 (CallerStart.outer HostTransport.nativeStore ⟨0⟩))
    exact hs.trans (Relation.ReflTransGen.single hl)
  | trap =>
    have ht : Steps host (nativeWrap t (values p ++ [.trap])) (nativeWrap t [.trap]) := by
      cases p with
      | nil => exact .refl
      | cons v vs =>
        apply Relation.ReflTransGen.single
        simpa only [nativeWrap, SequentialStart.nativeWrap, List.append_nil] using (Step.frame (Step.label
          (Step.pure (host := host) t (CallerStart.outer HostTransport.nativeStore ⟨0⟩) (.trapValues v vs [])) 0 []) 0
          (CallerStart.outer HostTransport.nativeStore ⟨0⟩))
    exact hs.trans (ht.trans (Relation.ReflTransGen.single (.frame (.pure _ _ (.labelTrap 0 [])) 0 _)))

 theorem native_two (host : HostSemantics Unit) (p : Values) (s t : Store Unit) (r : NativeResult)
    (h₁ : host () prepared.store [] (.returned s (.values p)))
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (h₂ : host () s [] (.returned t r))
    (hv : CallerStart.VoidResult (appendResult p r)) :
    Instantiation host HostTransport.nativeStore sourceModule [.func ⟨0⟩] t prepared.module (appendResult p r) := by
  have hc : Step host (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult t (appendResult p r)))
      (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.done t (appendResult p r))) := by
    generalize appendResult p r = z at *
    cases z with
    | trap => exact .pure _ _ (.frameTrap 0 _)
    | values vs =>
      have he : vs = [] := hv
      subst vs
      exact .pure _ _ (.frameDone 0 _ [] rfl)
  exact ⟨SequentialStart.valid, SequentialStart.imports, prepared, SequentialStart.prepare_exact, rfl,
    (native_raw_two host p s t r h₁ hf h₂).trans (Relation.ReflTransGen.single hc)⟩

 theorem native_second_divergence (host : HostSemantics Unit) (p : Values) (s : Store Unit)
    (h₁ : host () prepared.store [] (.returned s (.values p)))
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (h₂ : host () s [] .diverged) :
    InstantiationDiverges host HostTransport.nativeStore sourceModule [.func ⟨0⟩] := by
  have hs : Step host (nativeWrap s (values p ++ [.invoke ⟨0⟩])) (nativeWrap s (values p ++ [.invoke ⟨0⟩])) :=
    by simpa only [nativeWrap, SequentialStart.nativeWrap, values, List.map_nil, List.append_nil, List.nil_append] using
      (Step.frame (Step.label (Step.context (Step.invokeHostDiverges s (CallerStart.outer HostTransport.nativeStore ⟨0⟩)
        ⟨0⟩ ⟨[], []⟩ () [] hf rfl h₂) p []) 0 []) 0 (CallerStart.outer HostTransport.nativeStore ⟨0⟩))
  exact ⟨SequentialStart.valid, SequentialStart.imports, prepared, SequentialStart.prepare_exact,
    InfiniteTrace.of_steps (native_second_reached host p s h₁) ⟨fun _ => _, rfl, fun _ => hs⟩⟩
end Silmaril.Wasm.V1.SOS.SequentialRaw.Proofs
