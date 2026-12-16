module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Model
public import Silmaril.Wasm.Execution.Core.Entry.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.Body
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.State
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.Uniform
import Silmaril.Wasm.Execution.ForthEngine.Words.Thms
import Silmaril.Wasm.Execution.Core.Entry.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Wasm.Execution.Core.Intrinsic.Normalize.Thms

/-! # Exact invocations and the provider frame condition -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device.Proofs

open Core Numerics SingleThreaded SingleThreaded.Det

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H}
  {n base addr : Nat} {d : State} {vm : ModuleInst}

theorem preserves (q : Call) (disjoint : addr ∉ vm.mems) :
    Words.Preserves vm s (post n addr s q) := by
  rcases post_local (s := s) (n := n) (addr := addr) q with h | ⟨mi, h⟩ <;> rw [h]
  · exact .refl _ _
  · refine ⟨List.prefix_refl _, ?_, fun _ _ => rfl⟩
    intro a ha
    exact List.getElem?_set_ne (show addr ≠ a from fun e => disjoint (e.symm ▸ ha))

private theorem argc (q : Call) : (q.args.map Val.i32).length = q.word.signature.inputs := by
  cases q <;> rfl

theorem invoke_steps (live : Live n base addr s d) (q : Call) :
    Steps P host (q.source s base)
      ⟨post n addr s q, {}, (result (step n d q).2).toAdmin⟩ := by
  have len (vs : List Val) (hv : result (step n d q).2 = .values vs) :
      vs.length = q.word.signature.outputs := by
    cases hr : (step n d q).2 with
    | none => simp [hr, result] at hv
    | some ys =>
      rw [hr] at hv
      cases Result.values.inj hv
      simpa only [List.length_map] using output_arity q hr
  exact Words.invoke_body (live.installed q.word) (argc q) len (body_steps live q)

theorem finishes_iff (live : Live n base addr s d) (q : Call) {dest : Config H} {r : Result} :
    Entry.Finishes P host (q.source s base) dest r ↔
      dest = ⟨post n addr s q, {}, (result (step n d q).2).toAdmin⟩ ∧ r = result (step n d q).2 := by
  constructor
  · intro h
    have other : Entry.Finishes (profile neverFail) noHost (q.source s base) dest r :=
      ⟨uniform_steps (live.installed q.word) (argc q) h.1, h.2⟩
    exact Entry.finishes_unique other ⟨invoke_steps live q, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨invoke_steps live q, rfl⟩

theorem not_diverges (live : Live n base addr s d) (q : Call) :
    ¬ Diverges P host (q.source s base) := by
  intro hd
  exact Intrinsic.noHost_not_diverges_of_normal_form (invoke_steps live q)
    (fun _ => Step.result_stuck _) (uniform_diverges (live.installed q.word) (argc q) hd)

end Silmaril.Wasm.Execution.ForthEngine.Device.Proofs
