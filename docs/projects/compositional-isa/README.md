# Compositional ISA

## Checked guides

The current Lean development models register-only instruction semantics in three layers.
Register fragments describe state transitions. Layouts add typed names and footprints.
Architecture fragments use both for selected x86-64 and RV64I instructions. Memory
accesses, fetch and decoding are outside these fragments.

| Guide | Included in this release |
| --- | --- |
| [Register fragments](register-fragments.md) | Split register frames, fragment categories with contravariant reindexing (total, opcode-partial, no-successor, UB, relational), total inclusion and support restriction (`support ⊣ toOp`), extension order and UB-aware or union joins, compositional simulations, and address-aware steps with forget/reify |
| [Register layouts](register-layout.md) | Finite named, typed register layouts (`Finmap` of names to kinds, `RegisterSubset`), the category of name-injective, kind-preserving renamings that add registers, the functor to register frames and to register fragments (with and without addresses), promotion of an instruction from its minimal footprint, footprints of a fixed schema with widening and disjoint commutation, and aliases as views of one cell |
| [Architecture fragments](arch-fragments.md) | Single x86-64 (`ADD`, `ADDSS`, VEX.256 `VPXOR`, unmasked EVEX.512 `VPXORD`, `FCHS`) and RV64I (`ADD`, `ADDI`, `ADDW`) instructions on typed register footprints of a fixed `Finmap` schema (promotion along `Rename.ofNames`, `LayoutFrag`/`LayoutCFrag`, aliases as views): overlapping views on one canonical key, x87 TOP-relative slots and faults, families as partial maps with joins, common carriers, and proved agreement where the existing models cover the instructions |

## Design notes and roadmap

These proposals build on the checked guides and other Silmaril models. The following
proofs would connect the layers.

1. [A category of architecture fragments](architecture-category.md) — Fix a schema and
   outcome functor. Prove the category laws and naturality of `schemaHom` before
   extending arrows to renamed cells.
2. [Blocks and regions](blocks-and-regions.md) — Check expansion of a register-only RV64
   path with one split and a branch. Prove the converse under explicit entry and code
   coverage assumptions.
3. [Memory requests, effects and execution](memory.md) — Instrument one thread, prove
   exact log erasure and recover the existing semantics for request-free instructions.

The common question is what a change of representation preserves. Carry faults, event
order and every admitted scheduling point across block boundaries. Then prove that
program executions match the chosen SC or TSO handler on a supported Sail signature.
