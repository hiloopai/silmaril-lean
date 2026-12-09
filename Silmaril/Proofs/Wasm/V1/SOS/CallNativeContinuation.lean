module
public import Silmaril.Wasm.V1.SOS.CallNative.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallNative.Proofs
open Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution
variable {H : Type} {host : HostSemantics H}
def genericWrap (f : Frame) (s : Store H) (code : List Admin) : Config H :=
  ⟨s, f, [.frame 0 f [.label 0 [] code]]⟩

theorem generic_call_step (s : Store H) (f : Frame) (p : Values) (tail : List Admin) (x : FuncIdx) (a : FuncAddr)
    (hm : f.module.funcs[x.toNat]? = some a) :
    Step host (genericWrap f s (values p ++ .source (.call x) :: tail))
      (genericWrap f s (values p ++ .invoke a :: tail)) := by
  simpa only [genericWrap, List.append_assoc, List.singleton_append] using
    (Step.frame (Step.label (Step.context (Step.call s f x a hm) p tail) 0 []) 0 f)

theorem generic_host_return (s t : Store H) (f : Frame) (p : Values) (tail : List Admin)
    (a : FuncAddr) (hh : H) (r : NativeResult)
    (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ hh)) (ho : host hh s [] (.returned t r)) :
    Step host (genericWrap f s (values p ++ .invoke a :: tail)) (genericWrap f t (values p ++ result r ++ tail)) := by
  simpa only [genericWrap, values, List.map_nil, List.nil_append, List.append_assoc, List.singleton_append] using
    (Step.frame (Step.label (Step.context (Step.invokeHost s t f a ⟨[], []⟩ hh [] r hf rfl ho) p tail) 0 []) 0 f)

theorem generic_continuation_values (s t : Store H) (f : Frame) (p q : Values) (tail : List Admin)
    (x : FuncIdx) (a : FuncAddr) (hh : H) (hm : f.module.funcs[x.toNat]? = some a)
    (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ hh)) (ho : host hh s [] (.returned t (.values q))) :
    Steps host (genericWrap f s (values p ++ .source (.call x) :: tail)) (genericWrap f t (values (p++q) ++ tail)) := by
  have hs := (Relation.ReflTransGen.single (generic_call_step (host := host) s f p tail x a hm)).trans
    (Relation.ReflTransGen.single (generic_host_return s t f p tail a hh (.values q) hf ho))
  simpa only [result, values, List.map_append, List.append_assoc] using hs

theorem generic_clear_trap (t : Store H) (f : Frame) (p : Values) (tail : List Admin) :
    Steps host (genericWrap f t (values p ++ .trap :: tail)) (genericWrap f t [.trap]) := by
  cases p with
  | cons v vs =>
    apply Relation.ReflTransGen.single
    simpa only [genericWrap, List.append_assoc, List.singleton_append] using
      (Step.frame (Step.label (Step.pure (host := host) t f (.trapValues v vs tail)) 0 []) 0 f)
  | nil =>
    cases tail with
    | nil => exact .refl
    | cons i rest => exact Relation.ReflTransGen.single (.frame (.label (.pure _ _ (.trapTail i rest)) 0 []) 0 f)

theorem generic_continuation_trap (s t : Store H) (f : Frame) (p : Values) (tail : List Admin)
    (x : FuncIdx) (a : FuncAddr) (hh : H) (hm : f.module.funcs[x.toNat]? = some a)
    (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ hh)) (ho : host hh s [] (.returned t .trap)) :
    Steps host (genericWrap f s (values p ++ .source (.call x) :: tail)) (genericWrap f t [.trap]) :=
  (Relation.ReflTransGen.single (generic_call_step (host := host) s f p tail x a hm)).trans
    ((Relation.ReflTransGen.single (generic_host_return s t f p tail a hh .trap hf ho)).trans
      (by simpa only [result, List.append_assoc, List.singleton_append] using generic_clear_trap (host := host) t f p tail))
end Silmaril.Wasm.V1.SOS.CallNative.Proofs
