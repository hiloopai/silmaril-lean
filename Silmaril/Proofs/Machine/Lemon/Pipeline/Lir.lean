module

public import Silmaril.Machine.Lemon.Pipeline.Lir.Defs

namespace Silmaril.Machine.Lemon.Pipeline.IR.Proofs

open Silmaril.Semantics.FunctionBag
open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {α L T E F R C P SO PO Reg Hook World : Type} [DecidableEq Reg]
variable {Actions : Signature.{0, 0}} {Observe : Actions.Request → Type}
variable {api : Interface T E F R C SO PO Reg Hook World Actions Observe}
variable {model : Model α L T E F R C P SO PO}
variable {actions : Operations.Contract Actions World Observe}

public theorem checked (valid : api.Valid model actions) {q before raw}
    (admitted : model.admits q before) (run : api.Returns q before raw) :
    api.Post model actions q before raw := by
  obtain ⟨out, decoded⟩ := valid.decode q before raw admitted run
  have allValid : ∀ receipt ∈ out.receipts, Operations.Receipt.Valid actions receipt := by
    intro receipt member
    obtain ⟨i, inTyped, rfl⟩ := List.mem_iff_getElem.mp member
    have matched := decoded.2.2.1
    have inRaw : i < raw.calls.length := matched.length_eq.symm ▸ inTyped
    exact valid.providers q before raw admitted run raw.calls[i]
      (List.mem_of_getElem rfl) out.receipts[i] (matched.get inRaw inTyped)
  exact ⟨out, decoded, allValid, valid.body q before raw out admitted run decoded allValid⟩

public theorem method (valid : api.Valid model actions) {q before}
    (admitted : model.admits q before) :
    ∃ f, api.bag.entry (exportOf q) = some f ∧
      api.bag.MethodContract api.link (api.watch q before) f (api.args q before) (api.memory before)
        (fun calls values out => api.Post model actions q before ⟨calls, values, out⟩) := by
  obtain ⟨raw, f, start, entry, starts, run⟩ := valid.progress q before admitted
  exact ⟨f, entry, start, starts, ⟨raw.calls, raw.values, raw.memory, run⟩,
    fun calls values out returns => checked valid admitted ⟨f, start, entry, starts, returns⟩⟩

public theorem sound (valid : api.Valid model actions) :
    api.runner.Satisfies model.contract ∧ api.runner.RespectsImports model.admits actions := by
  have returns : ∀ {q before reply after events receipts}, model.admits q before →
      api.runner q before reply after events receipts →
      (∀ receipt ∈ receipts, Operations.Receipt.Valid actions receipt) ∧
        model.post q before reply after events := by
    rintro q before reply after events receipts admitted ⟨raw, run, decodes⟩
    obtain ⟨out, observed, imports, post⟩ := checked valid admitted run
    have eq := Option.some.inj (observed.1.symm.trans decodes.1)
    cases eq
    exact ⟨imports, post⟩
  refine ⟨⟨fun admitted run => (returns admitted run).2, ?_⟩,
    fun admitted run => (returns admitted run).1⟩
  intro q before admitted
  obtain ⟨raw, run⟩ := valid.progress q before admitted
  obtain ⟨out, decoded⟩ := valid.decode q before raw admitted run
  exact ⟨out.reply, out.after, out.events, out.receipts, raw, run, decoded⟩

end Silmaril.Machine.Lemon.Pipeline.IR.Proofs
