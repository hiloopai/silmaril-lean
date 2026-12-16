module

public import Silmaril.Wasm.Execution.ForthEngine.Single.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Single.Exact

/-! # Exact finite invocations of the installed resident interpreter -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Single

open Core Numerics SingleThreaded.Det

variable {H W : Type} {P : Profile} {host : HostSemantics H} {e : Engine}
  {view : Store H → W} {inv : Store H → Prop} {provider : Machine.Provider W Nat}
  {x y : State W} {s t : Store H} {op : Step.Basic} {r : Result}

theorem Rep.mem_member (h : Rep e view inv x s) : e.ma ∈ e.instance_.mems :=
  List.mem_of_getElem? h.mem

/-- Every source answer has a matching installed Core invocation. Conversely,
every finite Core answer has a matching source transition. Both directions
reestablish the full representation, including after a trap or throw. -/
theorem exact_basic (hh : host = noHost ∨ HostOk host) (hb : e.bounds.valid)
    (contract : Contract P host e view inv provider) :
    Session.Exact (basic P e provider) (Session.Engine.invoked P host e.base) (Rep e view inv) :=
  Proofs.exact_basic hh hb contract

end Silmaril.Wasm.Execution.ForthEngine.Single
