module

public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Dispatch.Reflection.Basic

/-! # Exact results of balanced dispatch -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch

open Core Numerics Register

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}
  {selector fallback : Expr} {arms : List Expr} {id : BitVec 32} {r : Result}

/-- If the selected arm can leave a label only with a Core result, then
dispatch also has that property. Unselected arms are unrestricted. -/
theorem exits (bound : arms.length < 2 ^ 32)
    (read : ∀ rest, Forced P host ⟨s, f, expression selector ++ rest⟩ ⟨s, f, constI32 id :: rest⟩)
    (leaf : ResultExits P host 1 ⟨s, f, expression (arms[id.toNat]?.getD fallback)⟩) :
    ResultExits P host 1 ⟨s, f, expression (emit selector arms fallback)⟩ :=
  (Proofs.reflect bound read leaf).1

/-- The same finite result, store and frame are reachable from the chosen arm
and from dispatch. Only the repeated selector reads must be deterministic.
The exit condition excludes branches that an added label might capture. -/
theorem steps_iff (bound : arms.length < 2 ^ 32)
    (read : ∀ rest, Forced P host ⟨s, f, expression selector ++ rest⟩ ⟨s, f, constI32 id :: rest⟩)
    (leaf : ResultExits P host 1 ⟨s, f, expression (arms[id.toNat]?.getD fallback)⟩) :
    Steps P host ⟨s, f, expression (emit selector arms fallback)⟩ ⟨t, g, r.toAdmin⟩ ↔
      Steps P host ⟨s, f, expression (arms[id.toNat]?.getD fallback)⟩ ⟨t, g, r.toAdmin⟩ :=
  (Proofs.reflect bound read leaf).2 t g r

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch
