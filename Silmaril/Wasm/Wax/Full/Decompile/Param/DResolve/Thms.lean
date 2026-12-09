module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDResolve

@[expose] public section

/-! # Resolve and Core projection of the declared-local lowered target

**Local name lookup.** These are the facts the resolver needs about a function's local space.
* `localName_injective`: the names `x_k` are distinct.
* `resolve_dSpace`: production `Space.resolve` succeeds only on a name that occurs exactly once.
  It finds `x_k` at index `k` in `dSpace n` for every `k < n`.
* `dSpace_dLowered`: production names a function's locals by its parameter names, then its
  declared locals' names. For `dLowered f` that is `x_0, x_1, x_2, …, x_{nl+1}`, which is
  `dSpace (2 + nl)`.
* `resolve_dLowered_local`: so every local `x_k`, `k < 2 + nl`, resolves to `k` there.
* `valType_dLocals`: each declared local's type resolves to `bval t`, in declaration order.

**The module.** `resolveToCore_dLowered`: production resolution and Core projection
(`resolveToCore`) of the explicit lowered module `dLowered f` return exactly `dMod f`. This holds
for every `DFn`: every integer type, number of declared locals, list of writes and result read.
There is **no lowering premise**, and no elaboration or typed lowering is involved. Nothing here
states that production lowering produces `dLowered f`.

**The conditional pipeline.** `pipeline_d_of`: production `RoundTrip.pipeline` (decompile, render,
parse, lower, resolve, Core projection) returns `dMod f` itself. This is **strictly conditional**
on the lowering premise `Task.lowerD f`, which is not proved here.

**The zero-local case** is the parameter-write lane's target, module and lowering premise
(`dLowered_ofPw`, `dMod_ofPw`, `lowerD_ofPw_iff`).

These are structural claims about production's resolve and Core projection stages. They make no
claim about semantic equivalence, and none about modules outside the declared-local subprofile. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-! ## Local name lookup -/

/-- The local names `x_k` are distinct. -/
theorem localName_injective : Function.Injective Convert.localName :=
  fun _ _ h => Proofs.Wasm.Wax.Full.Decompile.Param.DResolveP.localName_inj h

/-- **Unique lookup.** Production resolution finds `x_k` at index `k` in `dSpace n`. -/
theorem resolve_dSpace {n k : Nat} (hk : k < n) :
    Resolve.Space.resolve (dSpace n).toArray "local" (.id (Convert.localName k)) = .ok k :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DResolveP.resolve_dSpace hk

/-- The parameter names, then the declared locals' names, are `dSpace (2 + nl)`. -/
theorem dSpace_dLowered (f : DFn) :
    [some (Convert.localName 0), some (Convert.localName 1)] ++ (dLocals f).map (·.1) =
      dSpace (2 + f.nl) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DResolveP.lsp_d f

/-- Every local of `dLowered f` resolves to its index in the resolver's local space. -/
theorem resolve_dLowered_local (f : DFn) {k : Nat} (hk : k < 2 + f.nl) :
    Resolve.Space.resolve
        ([some (Convert.localName 0), some (Convert.localName 1)] ++ (dLocals f).map (·.1)).toArray
        "local" (.id (Convert.localName k)) = .ok k := by
  rw [dSpace_dLowered]; exact resolve_dSpace hk

/-- The declared locals' types resolve to `bval t`, one per declared local, in order. -/
theorem valType_dLocals (f : DFn) (env : Resolve.Env) :
    (dLocals f).mapM (fun p => Resolve.valType env p.2) = .ok (List.replicate f.nl (bval f.t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DResolveP.dLocals_length f ▸
    Proofs.Wasm.Wax.Full.Decompile.Param.DResolveP.mapM_valType env f.t (dLocals f)
      (Proofs.Wasm.Wax.Full.Decompile.Param.DResolveP.dLocals_ty f)

/-! ## The module -/

/-- **Resolve and Core projection** of the explicit lowered target, with no lowering premise. -/
theorem resolveToCore_dLowered (f : DFn) : resolveToCore (dLowered f) = .ok (dMod f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DResolveP.resolveToCore_dLowered f

/-- **The production pipeline returns the module**, conditional on the lowering premise. -/
theorem pipeline_d_of (f : DFn) (hL : Task.lowerD f) :
    RoundTrip.pipeline (dMod f) = .ok (dMod f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DResolveP.pipeline_d_of f hL

/-- With no declared locals, the target is the parameter-write lane's. -/
theorem dLowered_ofPw (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (r : Fin 2) :
    dLowered (DFn.ofPw t ws r) = pwLowered t ws (.param r) := rfl

/-- With no declared locals, the module is the parameter-write lane's. -/
theorem dMod_ofPw (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (r : Fin 2) :
    dMod (DFn.ofPw t ws r) = pwMod t ws (.param r) := rfl

/-- With no declared locals, the lowering premise is the parameter-write lane's. -/
theorem lowerD_ofPw_iff (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (r : Fin 2) :
    Task.lowerD (DFn.ofPw t ws r) ↔ Task.lowerPw t ws (.param r) := Iff.rfl

/-! ## Kernel-checked representative -/

/-- Two declared `i64` locals: `x_3 = x_0 * x_1; x_2 = x_1 - x_0; x_1 = x_0;`, then `x_3`. -/
def dResTwo : DFn where
  t := .i64
  nl := 2
  ws := [(⟨3, by decide⟩, .bin .mul (.param 0) (.param 1)),
    (⟨2, by decide⟩, .bin .sub (.param 1) (.param 0)), (⟨1, by decide⟩, .param 0)]
  r := ⟨3, by decide⟩
  bounded := by decide
  readAfterWrite := Or.inr (by simp)

/-- **Kernel-checked representative.**
* The module's function has the locals `i64, i64` and the body
  `local.get 0; local.get 1; i64.mul; local.set 3; local.get 1; local.get 0; i64.sub;
  local.set 2; local.get 0; local.set 1; local.get 3`.
* Production `resolveToCore` of the explicit lowered target returns the module, with no lowering
  premise.
* The production pipeline returns the module, given the lowering premise. -/
theorem dResTwo_representative :
    (dMod dResTwo).funcs.map (fun g => (g.locals, g.body)) =
      [([.num (.int .i64), .num (.int .i64)],
        [.localGet ⟨⟨0, by decide⟩⟩, .localGet ⟨⟨1, by decide⟩⟩, .intBinOp .i64 .mul,
          .localSet ⟨⟨3, by decide⟩⟩, .localGet ⟨⟨1, by decide⟩⟩, .localGet ⟨⟨0, by decide⟩⟩,
          .intBinOp .i64 .sub, .localSet ⟨⟨2, by decide⟩⟩, .localGet ⟨⟨0, by decide⟩⟩,
          .localSet ⟨⟨1, by decide⟩⟩, .localGet ⟨⟨3, by decide⟩⟩])] ∧
    resolveToCore (dLowered dResTwo) = .ok (dMod dResTwo) ∧
    (Task.lowerD dResTwo → RoundTrip.pipeline (dMod dResTwo) = .ok (dMod dResTwo)) :=
  ⟨rfl, resolveToCore_dLowered _, pipeline_d_of _⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
