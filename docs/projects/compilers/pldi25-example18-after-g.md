# PLDI 2025 Example 18 after the call to g

`Example18.OpenCall.resume_f_then_g` returns the two `afterG` expressions,
an Active frame, and the caller preservation evidence across `g`.
`Example18.after_g_to_suffix` reaches the literal suffix redexes from these
expressions. `Example18.post_g_suffix_of_resume` applies the universal
suffix match at the resumed target expression.
[Lean statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/AfterG/Thms.lean)
[#6263](https://github.com/hiloopai/silmaril-lean/pull/6263)
[#6262](https://github.com/hiloopai/silmaril-lean/pull/6262)

## Frozen sources

Paths are relative to `coq_artifact/simuliris/theories/tree_borrows/`.
The frozen ZIP has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `examples/protected/mutable_reorder_write_up_activated_paper.v:25–48,112–136`
  gives the source-only `Copy` and pure reduction after `g`, followed by the
  literal source store. The target goes straight to `Free`.
- `notation.v:43–44` expands the dereference to `Deref (Copy x)`.
  `examples/lib.v:7–8` fixes the scalar size to one.
  `expr_semantics.v:458–459,489–491`, `bor_semantics.v:890–898`, and
  `lang.v:364–373` give the pure dereference and the composed heap and
  borrow steps for the positive-size copy.
- `step_laws/steps_local.v:71–101` uses the local heaplet to obtain the
  read and proves that the borrow trees are unchanged. The later store and
  exit anchors are in the [suffix note](pldi25-example18-endcall.md).

## Checked seam

The retained source heap lookup gives the exact pointer value copied from the
local cell. The local allocation has one Active unprotected item. Source
well-formedness makes its permission entry explicitly initialized and Active.
The local read succeeds and materializes that same entry, so the sparse map
is identical, including explicit entries and all other offsets. Copy
therefore leaves the shared state identical, and pure dereference exposes
the place for the zero store. Both reductions run under the write and the
anonymous let. The target uses zero steps to reach its literal free. The
protected entry's path ends in its numeric tag, so the tag stored in the
pointer is the protected write's tag.

The adapter consumes `FramedState` and `PreservesCaller` at the output of
`resume_f_then_g`. It uses `preserve_store_premises` to transport the pre-`g`
protected ownership, paired local cleanup facts, and target zero. The
returned frame supplies `StateRel`, source well-formedness and
`ActivatedRetag`. All survive the two source reductions because the state
is identical. The scalar relation supplies its integer-zero instance.

The resumed target can step. Every first target reduction has five source
steps in `AfterGStep`, comprising the copy, dereference and three steps of
the checked suffix. The remaining three target reductions use the existing
universal match through the protector exit and empty return.
`AfterGStep` includes those suffix reductions. The result is local to the
literal continuations and the admitted open-call frame. Interleaved
scheduling uses the separate premises in the [suffix note](pldi25-example18-endcall.md#scheduler-premises).
