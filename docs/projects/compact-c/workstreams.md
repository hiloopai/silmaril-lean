# Workstream reference

The shared interfaces are `Silmaril.Compiler.C.Flow.{Defs,Thms}`. Build
dialects independently against them; do not edit the original compact codec,
extractor, source origins or explorer manifests. Each dialect owns its
`Decl/Expr/State/Value/Stop` types and its `Flow.Semantics` value.
For what is currently checked, use the [capability matrix](capabilities.md).

| Workstream | Module ownership and first interface | Prototype acceptance |
| --- | --- | --- |
| **Shared Flow** | `Silmaril.Compiler.C.Flow.{Defs,Thms}`, `Silmaril.Compiler.C.Compact.Flow.{Defs,Thms,Examples}`, `Silmaril.Proofs.Compiler.C.{Flow,CompactFlow}`. | Check declaration and body laws and preserve the exact v1 artifact and proof bindings through the signed-int adapter. |
| **Layout and pointers** | `Silmaril.Compiler.C.Compact.Layout.{Defs,Thms,Codec}` with proofs in `Silmaril.Proofs.Compiler.C.CompactLayout`. `Layout.semantics : Flow.Semantics Layout.Decl Layout.Expr Layout.State Layout.Value Layout.Stop` uses a fixed target ABI. | Relate live object IDs, member offsets, bounds and initialization. Check a struct field read through Ail/Core. Bound pointer addition by the same live array, allowing formation at one-past and requiring a live cell for a load. |
| **Scalars and casts** | `Silmaril.Compiler.C.Compact.Scalar.{Defs,Thms,Codec}` with proofs in `Silmaril.Proofs.Compiler.C.CompactScalar`. `Scalar.semantics : Flow.Semantics Scalar.Decl Scalar.ErasedExpr Scalar.State Scalar.Value Scalar.Stop` evaluates erased terms. `Scalar.ErasedExpr.admit` checks scope and the expected result type. | Cover integer casts with initialized entries, fuel and the chosen conversion profile. Check concrete Core binary64 parameter operations and named `char[]` initialization and decay. |
| **Kinded holes** | `Silmaril.Compiler.C.Compact.Template.{Defs,Thms,Codec}` with proofs in `Silmaril.Proofs.Compiler.C.CompactTemplate`. `Program.instantiate : Program → Filling → Except String (Flow.Body Unit Compact.Expr)` checks the signed-int dialect. | Check expression and statement IDs, slot prefixes and one fill per ID. Use local semantic premises for pairwise agreement. The doubling theorem additionally requires a valid entry, value bounds and fallthrough with the extended store. |

The pinned [Core floating model](../../../Silmaril/Cerberus/Floating/Defs.lean)
uses binary64 for all real C types, with nearest-even rounding and gradual
underflow. The separate C3 interpreter's binary32 operations are not evidence
of binary32 behavior in Core. The selected
[`Functions.elaborate`](../../../Silmaril/Cerberus/Elaboration/Functions/Defs.lean)
path does not accept floating literals, explicit floating casts, floating
returns from defined functions, or anonymous string objects. Keep those as
explicit refusals on that path. A named array check should specify its bytes,
terminator, storage duration and access bounds; it says nothing about
anonymous literal pooling or identity.

## Handoff and integration

1. Start C2 and C3 in parallel from C1. No common sum type, global type registry or
   layout/scalar cross-import is required. Use distinct module and fixture
   directories (`examples/compiles-to/compact-layout/` and
   `examples/compiles-to/compact-scalar/`). Keep parser coverage, capability
   rejection and runtime errors distinct.
2. Once both independently have a working model, choose shared value/storage
   representation at integration, not now. The first joint exercise is a
   typed read of a struct field followed by a scalar cast, with explicit
   intermediate value/state relations and a same-source Ail/Core check. If a
   capability cannot be combined without losing provenance, leave it refused.
3. Use a dialect-specific, versioned S-expression encoding and test exact
   roundtrips and malformed documents. Add a separate origin map for fresh
   occurrences. Bind exact bytes to Lean declarations before a viewer badge
   claims a proof; pretty text, formatting bytes and heap size are different
   measures. Integrate the explorer once per dialect, without inventing
   evidence or reusing C coordinates.
4. Per milestone: list supported and refused forms, specify the ABI and entry
   conditions, add a non-example semantic theorem and a small checked example,
   run warning-as-error builds and kernel replay. Treat Ail extraction,
   elaboration equality, generic agreement/refinement and concrete Core runs
   as different evidence. If a generic Core result is not feasible, name the
   missing state relation or simulation lemma precisely.
