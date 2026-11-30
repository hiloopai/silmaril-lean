# Rust model traces as typed RVSDG imports

The three sequential Rust models each supply a name family, operand types and
the existing model step. An import named `n` consumes the model state and a
value of its declared operand sort, then produces the successor state. Tags,
handles, payloads and borrow kinds are supplied as typed region arguments.
The model step supplies the observation or fault. [Typed RVSDG import equations](rvsdg-import-institution.md)

| Fragment | Import operands | Distinguishing traces |
| --- | --- | --- |
| Stacked Borrows | `retag` takes a numeric tag. `write` takes a tag and an `Int`. | Child then parent writes succeed. Reversing those writes faults on the popped child tag. |
| Tree Borrows | `read` takes a path tag. `write` takes a tag and a `UInt8`. `retag` takes a parent tag and borrow kind. | A foreign read leaves a mutable reservation that can activate. A write through one mutable sibling disables a later write through the other. |
| RustBelt `Cell` | `read` and `get` take a handle. `set` and the candidate `write` take a handle and a 32-bit word. | A `Cell` set is visible through an alias and the ordinary word stays unchanged. A direct write through a shared handle faults. |

## Lowering and execution

`ActionScript.Imports.signature adapter.Name` gives the typed import signature.
`lower (adapter.names actions)` builds one binding per import using
`Signature.bind` and collects it into a numbered graph with `Term.toGraph`.
The first state wire comes from the entry and each later state wire comes from
the preceding vertex. The graph reads each operand from its own entry port,
which supports heterogeneous imports within a trace. `adapter.input` packs
the starting state and encoded operands. Each adapter proves that decoding
recovers the original action for every candidate call.

`adapter.run` calls the action-script bridge's `runGraph`. The name
interpretation transports across the opcode's profile equality and invokes
`StackedBorrows.step`, `TreeBorrows.State.step`, or `RustBelt.step`.
`ExceptT` stops execution at the first fault. The underlying observation
list retains every successful observation, in action order at the boundary.
The result is a pair of that list and `Except Fault State`. For Tree Borrows
and RustBelt this exposes a successful prefix even when the model-local
`run` returns only a diagnostic.

`Adapter.run_eq_replay` proves equality between numbered execution and
direct sequential replay of the supplied step function for every list of
actions and starting state. The equality includes the final state on success,
the original diagnostic on error, and the entire successful observation prefix
in either case.

## Scope and sources

The theorem relates numbered RVSDG execution to the repository's finite
operational fragments. Its inputs are candidate action lists with supplied
operands. Source or MIR lowering, validation of those action lists, loops,
concurrency, C, and correspondence with the full papers, Miri or Rust source
semantics are outside its scope.

- Ralf Jung, Hoang-Hai Dang, Jeehoon Kang and Derek Dreyer, *Stacked Borrows:
  An Aliasing Model for Rust*, POPL 2020, §3.2 and §§6.1–6.3, Figs. 2–4.
  The authors' PDF has SHA-256
  `a342838a2c5c566e0374cad1f583837ed9c8abb68b62ec5ecc076c469c5d3439`.
  [DOI](https://doi.org/10.1145/3371109) · [PDF](https://plv.mpi-sws.org/rustbelt/stacked-borrows/paper.pdf)
- Neven Villani, Johannes Hostert, Derek Dreyer and Ralf Jung, *Tree Borrows*,
  PLDI 2025, Fig. 1 and §§2.1–2.3, 3.2. The distinguishing traces follow
  §2.2 Examples 7 and 8. [DOI](https://doi.org/10.1145/3735592)
- Ralf Jung, Jacques-Henri Jourdan, Robbert Krebbers and Derek Dreyer,
  *RustBelt: Securing the Foundations of the Rust Programming Language*,
  POPL 2018, §§2.5.1, 4.3, 5.3 and 6.1. The authors' PDF has SHA-256
  `cadcc31e287cdb19b9faeffd807d85496c235b45259a16f9c1ac3a8acfad5cd9`.
  [DOI](https://doi.org/10.1145/3158154) · [PDF](https://plv.mpi-sws.org/rustbelt/popl18/paper.pdf)

## Checks

The example module covers one success and one fault per model. Stacked
Borrows and RustBelt use kernel reduction. Tree Borrows uses executable
`#guard` checks through the model's public API.

```sh
lake build --wfail +Silmaril.SSA.RVSDG.ActionScript.Imports.Thms +Silmaril.Languages.Rust.PaperImports.Examples
```
