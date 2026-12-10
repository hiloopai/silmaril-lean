# The validator as a preflight: semantic validation in front of a downstream machine

[The validator](pds-validator.md), `Clause.clProgram`, decides `Checker.valid` of the decoded
query on every bit string. When it accepts, it halts with the bits back on the input stack, the
echo empty and every counter clear (`clReady`). This topic replaces that one halt with a jump
into a **downstream machine**. The validator and the downstream machine are unchanged. The
integration is a separate module.

[`Preflight.Defs`](../../../Silmaril/Computability/Pds/Preflight/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Preflight/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Preflight/Examples.lean)

## The interface

```lean
structure Downstream where
  J : Type                                         -- its own extra stacks
  Δ : J → Type                                     -- their alphabets
  Λ : Type                                         -- its labels
  m : Λ → TM2.Stmt (extAlph alph Δ) Λ St           -- grammar stacks + its own, state St
  entry : Λ
```

A compatible machine runs on the grammar's input, echo and counter stacks, plus stacks of its
own, with the grammar's state type. `preflight D` has stacks `Stk ⊕ D.J` and labels
`QLbl ⊕ D.Λ`:

| label | statement |
| --- | --- |
| `inl accLabel` (`.sw .s18 .acc`) | `load start; goto (inr D.entry)` — **the one change** |
| `inl l`, any other | `extStmt (relabel inl (clProgram l))`: the validator's own statement, on the shared stacks |
| `inr l` | `relabel inr (D.m l)`: the downstream machine, unchanged |

The input, echo and counter stacks are shared, not copied. The only stacks added are the
downstream machine's own. `clProgram` runs `acceptStmt` at `accLabel` (load `accept`, halt) in
one transition. The splice also takes one transition, so the transition count is preserved
exactly.

## What is proved, for arbitrary bits

| theorem | statement |
| --- | --- |
| `clLang_iff_rawQuery` | `clLang bs = true ↔ ∃ q, rawQuery bs = some q ∧ valid q = true` |
| `preflight_reject` | if the validator rejects, the preflight halts in **the validator's own rejecting configuration**, after the same number of transitions (within `clBound`), with the downstream stacks empty |
| `preflight_rawQuery_none` | the same, when `rawQuery bs = none` (syntax: truncated, odd, malformed, trailing bits) |
| `preflight_invalid` | the same, when `rawQuery bs = some q` and `valid q = false` |
| `preflight_enter` | if the validator accepts after **exactly** `j` transitions, the preflight is at `D.entry` after exactly `j` transitions. The input stack holds the original bits, and the echo, every counter and every downstream stack are empty |
| `preflight_valid` | on every valid raw string: the above, with `j ≤ clBound |bs|` |
| `preflight_then` | after the handover, every downstream run carries over with its count added |
| `preflight_pack` | with `packDown` (the packer as a `Downstream`), on any valid raw string: the validator's count plus the packer's exact count to the final-states field, with `Pack.recs4` on the record stacks |

The proof uses three facts. First, away from `accLabel` one preflight transition is one
validator transition (`step_vcfg`, via `Wire.step_extCfg` and `ListStage.step_relabel`).
Second, `acceptStmt` always halts, so any validator run that does not end in the accepting halt
never visited `accLabel` and carries over unchanged (`runs_vcfg`). Third, the accepting run is
`clEnter` followed by `clPassAll`, which reaches `accLabel` with the restored bits, and halting
runs are deterministic, so that run's count is the accepting count.

`clLang_iff_rawQuery` needed one new fact: `Grammar.toQuery` is injective. Together with
`specQuery_decQuery` and `Valid.sound`, it shows that a string the grammar accepts completely is
`tokensBits (encQuery q)` for the query it reads.

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Preflight/Examples.lean) runs the actual composite
`preflight packDown` in the kernel:

| input | result |
| --- | --- |
| `q18`, valid, 22 bits | at `accLabel` at 759; at the packer's entry at **760** (the validator alone accepts at 760), bits intact, echo, counters and records empty; at `760 + 35` at the final-states field with the declaration records `recs4` names |
| `q19`, decodes, queried state not a root | halts `reject` at **851**, the validator's count, no records |
| `q12`, decodes, queried state undeclared | halts `reject` at 497 |
| `q18` cut to 9 bits | `rawQuery = none`; halts `reject` at 12 |
| `q18` plus a trailing bit | `rawQuery = none`; halts `reject` at 30 |

## Not claimed

The preflight decides validity and then hands over. It decides nothing about reachability. The
packer, the store and the validator are not edited. Physical frame assembly and the rest of the
raw packing belong to separate work.
