module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Thms
import Silmaril.Wasm.Execution.Core.Entry.Invocation.Thms

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Proofs

open Core
variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H}
  {mi : ModuleInst} {s t : Store H} {q : Request} {a : Nat} {r : Reply}

theorem canonical_iff (ok : Admitted mi s q a) :
    Call P host mi s q t r ↔ ∃ res,
      Entry.Finishes P host (Core.invoke s a q.args) ⟨t, {}, res.toAdmin⟩ res ∧ r = .done res := by
  rw [Call.admitted_iff ok]
  constructor
  · rintro ⟨⟨_, f, code⟩, res, h, rfl, hr⟩
    obtain ⟨fi, ps, rs, hf, he, hn⟩ := ok.2
    have frame : f = {} := (Entry.Invocation.invoke_replay hf he hn.length_eq h).1
    have out : code = res.toAdmin := h.2
    subst f
    subst code
    exact ⟨res, h, hr⟩
  · rintro ⟨res, h, hr⟩
    exact ⟨_, res, h, rfl, hr⟩

end Silmaril.Wasm.Execution.ForthEngine.Session.Proofs
