# Compositional ISA

Compositional ISA builds register-only instruction semantics in three layers. Register
fragments provide the ISA-neutral semantics; register layouts add typed names and footprints;
architecture fragments use both to model selected x86-64 and RV64I instructions. The project
does not model memory accesses, instruction fetch or decoding.

| Guide | Included in this release |
| --- | --- |
| [Register fragments](register-fragments.md) | Split register frames, fragment categories with contravariant reindexing (total, opcode-partial, no-successor, UB, relational), total inclusion and support restriction (`support ⊣ toOp`), extension order and UB-aware or union joins, compositional simulations, and address-aware steps with forget/reify |
| [Register layouts](register-layout.md) | Finite named, typed register layouts (`Finmap` of names to kinds, `RegisterSubset`), the category of name-injective, kind-preserving renamings that add registers, the functor to register frames and to register fragments (with and without addresses), promotion of an instruction from its minimal footprint, footprints of a fixed schema with widening and disjoint commutation, and aliases as views of one cell |
| [Architecture fragments](arch-fragments.md) | Single x86-64 (`ADD`, `ADDSS`, VEX.256 `VPXOR`, unmasked EVEX.512 `VPXORD`, `FCHS`) and RV64I (`ADD`, `ADDI`, `ADDW`) instructions on typed register footprints of a fixed `Finmap` schema (promotion along `Rename.ofNames`, `LayoutFrag`/`LayoutCFrag`, aliases as views): overlapping views on one canonical key, x87 TOP-relative slots and faults, families as partial maps with joins, common carriers, and proved agreement where the existing models cover the instructions |
