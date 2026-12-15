module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invariant.Thms
public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Execution

/-! # Finite Core semantics of the resident builtin instruction -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {b : Bounds} {ws : Words.Table}
  {registered ready : Bool} {r : Result}

variable (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im) (live : Step.Live im mi.pages)
  (hb : b.valid) (sp : (im (.hdr .sp)).toNat ≤ b.data.toNat)
  (fetch : (im (.hdr .pc)).toNat < (im (.hdr .len)).toNat)
  (local0 : 0 < f.locals.length) (linked : Linked s f.module ws registered ready)

include hm rep live hb sp fetch local0 linked

/-- One actual admissible provider outcome is enough for forward simulation. -/
theorem steps (effect : Effect P host s f ma mi im b ws ready t g r) :
    Steps P host ⟨s, f, expression (body b ws registered)⟩ ⟨t, g, r.toAdmin⟩ :=
  (Proofs.body_matches hm rep live hb sp fetch local0 linked).steps effect

variable (conforms : Conforms P host s f ma mi im b ws ready)
include conforms

/-- Exact finite outcomes in any profile. No uniqueness of allocation or provider replies is needed. -/
theorem steps_iff :
    Steps P host ⟨s, f, expression (body b ws registered)⟩ ⟨t, g, r.toAdmin⟩ ↔
      Effect P host s f ma mi im b ws ready t g r :=
  let h := Proofs.body_matches hm rep live hb sp fetch local0 linked
  ⟨h.reflect conforms, h.steps⟩

/-- The adapter cannot escape an enclosing label by a branch, return or tail call. -/
theorem exits : ResultExits P host 1 ⟨s, f, expression (body b ws registered)⟩ :=
  (Proofs.body_matches hm rep live hb sp fetch local0 linked).exits conforms

end Silmaril.Wasm.Execution.ForthEngine.Builtin
