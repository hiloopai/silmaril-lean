# Example 18 anonymous returned-let frame

`Composite.WriteCopy.Example.framed_pointer_sequence` is the checked frame
transport seam after #7647. It starts with the installed writer called on the
public pointer, where the unframed singleton is `pointerStart`. The proof uses
the existing `External.Frame.transport` operator with the actual
`returned := var returned` frame. It preserves the guarded world and linear
resources, maps the postcondition through `fillPosition`, and retains the
source replay produced by the guarded write-copy, physical `EndCall`, and
return simulation.

`scheduled_prologue` remains the separate nine-selection certificate for the
physical empty-main allocation, call opening, and function-entry retag. This
increment does not compose that prologue with the framed simulation into a
whole empty-main theorem. The caller-frame physical bind and final return
selection still need a trace-level adapter that converts the `Entry.Scheduled`
run to the framed `Activation.Step` run. No canonical source suffix is used.

The theorem makes no claim about arbitrary contexts, concurrency, divergence,
whole-program adequacy, or deallocation. The frozen artifact remains pinned at
SHA-256 `13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
