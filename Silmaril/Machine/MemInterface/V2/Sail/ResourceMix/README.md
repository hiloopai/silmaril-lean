# Composing Sail resource interfaces

The common object is an `Extension.Model` with two additional typed
handlers on its state. Either projection retains the *same* memory
handler, environment transitions and state. A morphism uses one forward
simulation for all three handlers. Thus the two paths forgetting both
APIs agree even when memory access depends on live allocations or locks.

The intended instances pair `Alloc` with `Mutex` or `SQLiteMutex`.
`Bulk` can be layered on a single interface or the combination. Each
extra operation must respect the other resource's lifetime. A vocabulary
projection alone does not justify hiding effects in a mixed execution.
