# Bulk operations on shared Sail state

`Bulk.Mask` selects any subset of `memset`, `memcpy` and `memmove`.
`Bulk.api mask` contains only enabled calls. `Bulk.attach` takes an
`Extension.Model I T E` and a port on **that model's state**. To use another
`Extension.Extended` as the base, package its combined handler, unchanged
state and environment relation with `Bulk.combined`. No allocator or lock
implementation is hardcoded. `Bulk.reduct` restricts the mask while
`Extension.forget` drops the entire bulk vocabulary.

The port supplies the byte representation, a state view and replacement,
object and permission checks on resolved spans, and an isolation policy.
Copying transports the entire cell. Filling constructs a new cell from the
low eight bits of the integer. The observation boundary is one completed
call. A byte loop needs exclusive or otherwise isolated access for this
interpretation. The related intrinsically typed SSA calculus is by Neel Krishnaswami.
