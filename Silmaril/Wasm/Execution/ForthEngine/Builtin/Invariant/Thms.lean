module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Effect
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Invariant.Basic
import Silmaril.Wasm.Execution.ForthEngine.Register.Invocation.Thms

/-! # Preservation of linkage and accessibility after reservation -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin

open Core Numerics

variable {H : Type} {s t : Store H} {m : ModuleInst} {b : Bounds} {ws : Words.Table}
  {registered ready : Bool} {P : Profile} {ma : Nat} {mi next : MemInst} {im : Image}
  {d : Words.Descriptor} {sig : Words.Signature}

theorem Linked.setMem (h : Linked s m ws registered ready) (ma : Nat) (next : MemInst) :
    Linked (s.setMem ma next) m ws registered ready :=
  ⟨h.size, Words.installed_prefix h.installed (List.prefix_refl _), h.direct,
    fun r => (h.table r).preserve rfl, h.types⟩

theorem Linked.preserved (h : Linked s m ws registered ready) (hp : Words.Preserves m s t) :
    Linked t m ws registered ready :=
  ⟨h.size, Words.installed_prefix h.installed hp.funcs, h.direct,
    fun r => (h.table r).of_preserves hp, h.types⟩

theorem check_call (h : check P ma mi im b ws ready (.call d next)) :
    lookup ws ready (selector im) = some d ∧ d.sig.inputs ≤ (im (.hdr .sp)).toNat ∧
    (im (.hdr .sp)).toNat - d.sig.inputs + d.sig.outputs ≤ b.data.toNat ∧
    Step.Reserve P ma mi (need (im (.hdr .sp)).toNat d.sig) (some next) :=
  Proofs.check_call h

theorem reservation (rep : Memory.Rep mi im) (live : Step.Live im mi.pages)
    (inp : sig.inputs ≤ (im (.hdr .sp)).toNat)
    (cap : (im (.hdr .sp)).toNat - sig.inputs + sig.outputs ≤ b.data.toNat)
    (grant : Step.Reserve P ma mi (need (im (.hdr .sp)).toNat sig) (some next)) :
    Memory.Rep next im ∧ next.type.limits.max = mi.type.limits.max ∧
    next.pages = max mi.pages (Memory.pagesFor ((im (.hdr .sp)).toNat - sig.inputs + sig.outputs)) ∧
    ∀ j < max sig.inputs sig.outputs,
      (Loc.slot .data (im (.hdr .sp) - BitVec.ofNat 32 sig.inputs + BitVec.ofNat 32 j)).fits next.pages :=
  Proofs.reservation rep live inp cap grant

end Silmaril.Wasm.Execution.ForthEngine.Builtin
