module

public import Silmaril.Wasm.Execution.ForthEngine.Single.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Single.Local
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Single.External

/-! Combine the three possible leaves at each represented store. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Single.Proofs

open Core Numerics SingleThreaded.Det

variable {H W : Type} {P : Profile} {host : HostSemantics H} {e : Engine}
  {view : Store H → W} {inv : Store H → Prop} {provider : Machine.Provider W Nat}
  {x y : State W} {s t : Store H} {mi : MemInst} {im : Image} {op : Step.Basic} {r : Result}

theorem exact_basic (hh : host = noHost ∨ HostOk host) (hb : e.bounds.valid)
    (contract : Contract P host e view inv provider) :
    Session.Exact (basic P e provider) (Session.Engine.invoked P host e.base) (Rep e view inv) := by
  constructor
  · intro x s op y r old src
    obtain ⟨mi, im, hm, h, pages, cap⟩ := old.memory
    cases pick : op.action e.bounds im with
    | inr v =>
      obtain ⟨rfl, rfl⟩ := (source_query h pick).mp src
      exact ⟨s, (query_iff hb contract old hm h pick).mpr ⟨rfl, rfl⟩, old⟩
    | inl p =>
      by_cases ext : ∃ id, p = .external id
      · obtain ⟨id, rfl⟩ := ext
        obtain ⟨rfl, _⟩ := (Step.basic_external_iff h.state h.fits id).mp pick
        exact builtin_forward hh hb contract old hm h pages cap (Sum.inl.inj pick) src
      · exact ordinary_forward hh hb contract old hm h pages cap pick (fun id eq => ext ⟨id, eq⟩) src
  · intro x s op t r old run
    obtain ⟨mi, im, hm, h, pages, cap⟩ := old.memory
    cases pick : op.action e.bounds im with
    | inr v =>
      obtain ⟨rfl, rfl⟩ := (query_iff hb contract old hm h pick).mp run
      exact ⟨x, (source_query h pick).mpr ⟨rfl, rfl⟩, old⟩
    | inl p =>
      by_cases ext : ∃ id, p = .external id
      · obtain ⟨id, rfl⟩ := ext
        obtain ⟨rfl, _⟩ := (Step.basic_external_iff h.state h.fits id).mp pick
        exact builtin_backward hh hb contract old hm h pages cap (Sum.inl.inj pick) run
      · exact ordinary_backward hh hb contract old hm h pages cap pick (fun id eq => ext ⟨id, eq⟩) run

end Silmaril.Wasm.Execution.ForthEngine.Single.Proofs
