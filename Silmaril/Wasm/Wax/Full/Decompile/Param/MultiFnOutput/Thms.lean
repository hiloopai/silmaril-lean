module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutput.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnOutput

@[expose] public section

/-! # The resolver's full output for multi-function modules

**Main theorem.** `resolve_multiLowered_output`: production `Resolve.module_ {} (multiLowered fs)`
returns **exactly** `multiOutput fs R`, i.e. the payload `multiPayload fs R`, the `name` maps
`multiNames fs`, no target features, no code metadata and the default encoding. It holds for
every function list `fs` whose bodies satisfy `ResolvesBodyC fs.length (2 + nl) body (R f)`. This
is the same premise as #9867's payload theorem, and there is no fuel premise.

**Named projections**, so that a writer interface can take either the whole output or just
`{ payload := P }`:
* `multiOutput_payload`, `multiOutput_metadata`, `multiOutput_names` and
  `multiOutput_encoding`;
* `resolve_multiLowered_names`: the resolver's `name` maps, on their own.

**Payload shape**, as `@[simp]` field equations of `multiPayload fs R`. The types are
`[mgroup .i32, mgroup .i64]`, and there are no imports, tables, memories, tags, globals, start
function, element segments or data segments.

**Instance.** `resolve_ktreesLowered_output`: the `KTree` module, composed through
`ktreesLowered_eq_multi`. The resolver's output is `multiOutput` at `kmfn`, and each resolved
body projects to the tree's code.

**Not here:** writer framing, the `name` section's bytes, validation and non-default resolver
options. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The resolver's full output** of a multi-function module. -/
theorem resolve_multiLowered_output (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (h : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2)) :
    Resolve.module_ {} (multiLowered fs) = .ok (multiOutput fs R) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnOutputP.module_output fs R h

/-- The resolver's `name` maps of a multi-function module. -/
theorem resolve_multiLowered_names (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (h : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2)) :
    (Resolve.module_ {} (multiLowered fs)).map (·.metadata.names) = .ok (multiNames fs) := by
  rw [resolve_multiLowered_output fs R h]; rfl

/-! ## Projections -/

theorem multiOutput_payload (fs : List (String × MFn)) (R : MFn → List Target.BInstr) :
    (multiOutput fs R).payload = multiPayload fs R := rfl

theorem multiOutput_metadata (fs : List (String × MFn)) (R : MFn → List Target.BInstr) :
    (multiOutput fs R).metadata = { names := multiNames fs } := rfl

theorem multiOutput_names (fs : List (String × MFn)) (R : MFn → List Target.BInstr) :
    (multiOutput fs R).metadata.names = multiNames fs := rfl

theorem multiOutput_encoding (fs : List (String × MFn)) (R : MFn → List Target.BInstr) :
    (multiOutput fs R).encoding = {} := rfl

/-! ## The payload's fields -/

section
variable (fs : List (String × MFn)) (R : MFn → List Target.BInstr)

@[simp] theorem multiPayload_types : (multiPayload fs R).types = [mgroup .i32, mgroup .i64] := rfl
@[simp] theorem multiPayload_imports : (multiPayload fs R).imports = [] := rfl
@[simp] theorem multiPayload_tables : (multiPayload fs R).tables = [] := rfl
@[simp] theorem multiPayload_memories : (multiPayload fs R).memories = [] := rfl
@[simp] theorem multiPayload_tags : (multiPayload fs R).tags = [] := rfl
@[simp] theorem multiPayload_globals : (multiPayload fs R).globals = [] := rfl
@[simp] theorem multiPayload_start : (multiPayload fs R).start = none := rfl
@[simp] theorem multiPayload_elem : (multiPayload fs R).elem = [] := rfl
@[simp] theorem multiPayload_data : (multiPayload fs R).data = [] := rfl

end

/-! ## Instance: `KTree` modules -/

/-- The resolver's output of the `KTree` module is `multiOutput` at `kmfn`, and each resolved
body projects to the tree's Core code. -/
theorem resolve_ktreesLowered_output (fs : List (String × KFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    ∃ R : MFn → List Target.BInstr,
      Resolve.module_ {} (ktreesLowered fs) =
        .ok (multiOutput (fs.map fun p => (p.1, kmfn p.2)) R) ∧
      ∀ p ∈ fs, Bridge.toCoreInstrs (R (kmfn p.2)) = .ok p.2.2.code :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnOutputP.module_output_ktrees fs hlen hc

end Silmaril.Wasm.Wax.Full.Decompile.Param
