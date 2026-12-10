# TLA+ TLC helpers `:>` and `@@` on tagged values

This slice covers the two function-building helpers from the pinned standard
`TLC` module:

```tla
d :> e == [x \in {d} |-> e]
f @@ g == [x \in (DOMAIN f) \cup (DOMAIN g) |->
            IF x \in DOMAIN f THEN f[x] ELSE g[x]]
```

The module's other operators have no checked denotation here. *Specifying
Systems* §14.4 introduces both helpers with the TLC module.

## Mathematical semantics

`Graph.singleton d e` is `Graph.ofFn {d} (fun _ => e)`. `Graph.overlay g h`
is the graph on `g.domain ∪ h.domain` whose lookup is `g`'s where defined and
`h`'s otherwise. Domains may be infinite, and the operands may be any graphs.
[Tagged definitions](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/TLC/Defs.lean) · [Laws](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/TLC/Thms.lean)

| Law | Statement |
| --- | --- |
| `domain_singleton`, `lookup_singleton` | `d :> e` has domain `{d}`, maps `d` to `e` and has no other key. |
| `domain_overlay` | `DOMAIN (f @@ g) = DOMAIN f \cup DOMAIN g`. |
| `lookup_overlay` | `(f @@ g)` looks up `f`'s output where `f` has one and `g`'s otherwise (`Option.or`). |
| `lookup_overlay_of_mem_left` | At a key of `f`, shared or left-only, the left output wins. |
| `lookup_overlay_of_not_mem_left` | Off `DOMAIN f`, the result is `g`'s lookup. That covers right-only keys and keys outside both domains. |
| `relates_overlay` | The graph relation of `f @@ g`, in the same left-priority form. |
| `overlay_reference` | `Graph.overlay` equals the pinned body transcribed with `ofFn`, `IF` and `Value.apply`, for every missing-key policy. The body never reaches that policy. |
| `overlay_assoc`, `overlay_self` | `(f @@ g) @@ h = f @@ (g @@ h)` and `f @@ f = f`. |
| `overlay_of_domain_empty_left/right` | A graph with an empty domain, such as `<<>>` or `[x \in {} \|-> e]`, is a two-sided identity. |
| `overlay_of_subset` | If `DOMAIN g \subseteq DOMAIN f`, then `f @@ g = f`. |
| `overlay_comm_of_disjoint` | Disjoint domains commute. In general `@@` is not commutative: the fixture checks `(F @@ G)[2] = 20` and `(G @@ F)[2] = 30`. |

These denotations are noncomputable. They describe the mathematical
definitions, not TLC's Java value representation.

## Source selection and premises

`TLC.resolve` takes the parsed `Naturals`, `Sequences`, `FiniteSets` and `TLC`
trees. The caller attests that they come from the unedited bytes at TLA+
revision `bc1b506bdcad80bb518bf3776a9161c34ff0fc4c`, under reserved module
identities. `TLC.tla` reaches the other three through `LOCAL INSTANCE`. None
of their declarations is exported through TLC.

`Checked.lowerState` uses ordinary level-checked collection lowering. `:>`
(TLC unit 9) and `@@` (unit 10) expand from their own parsed bodies. No TLC
declaration has a direct interpretation, and `TLC.signature` contains only
the pinned Naturals stubs. Every other TLC declaration is withheld. Selecting
`Print`, `PrintT`, `Assert`, `JavaTime`, `TLCGet`, `TLCSet`, `Permutations`,
`RandomElement`, `Any`, `ToString` or `TLCEval` fails with a missing primitive
at that declaration's resolved ID. Their placeholder bodies are never read, so
tool side effects and debugging helpers get no mathematical meaning here.
Evaluate with the tagged collection and Boolean adapters and `TLC.external policy`.
[Source selector](../../../Silmaril/Logic/Temporal/TLA/DataElab/TLC/Defs.lean)

## Verification

The pinned inputs are checked in as source fixtures. The script verifies
their SHA-256 pins and builds the Lean test module with `--wfail`.

```sh
python3 -I scripts/tla-tlc/check.py
python3 -I scripts/tla-tlc/check.py --reference
```

The fixture defines `F == 1 :> 10 @@ 2 :> 20`, `G == 2 :> 30 @@ 3 :> 40` and
`Both == F @@ G`. With SANY's precedences, `:>` (7–7) binds more tightly than
`@@` (6–6). The Lean test module resolves the fixture and checks the pinned
declaration IDs, slots and `LOCAL INSTANCE` visibility. It quotes the lowered
terms and proves their values over arbitrary fixed policies and valuations.
A shape lemma covers every expansion of the `@@` body whose operands denote graphs.

- `Both[2] = 20` uses the shared key, so the left output wins. `Both[1] = 10` uses a left-only key, and `Both[3] = 40` uses a right-only key.
- `DOMAIN Both = {1, 2, 3}` and `(G @@ F)[2] = 30`.
- `[k \in {} |-> 0] @@ F = F` and `(F @@ G) @@ 4 :> 50 = F @@ (G @@ 4 :> 50)` hold by the identity and associativity laws.
- `Both[4]` is the fixed application policy `numeric .apply [Both, 4]`.
- `TRUE @@ F` goes through the pinned body's own `DOMAIN` and constructor
  policies. When those policies return non-sets, the result is
  `collection (.function (collection (.setUnion (numeric .domain [TRUE]) {1, 2})))`.
- A same-named module `TLC` under another identity keeps its own `:>` and `@@`
  bodies. A caller entry cannot replace the reserved module. The tool helpers
  above fail at their pinned IDs.

The module also audits the transitive axioms of these results and the
public laws: only `propext`, `Classical.choice` and `Quot.sound` appear.

The optional Java check builds SANY and TLC from the pinned archive. SANY
accepts the four standards and the fixture. TLC, which overrides `:>` and
`@@` with `MakeFcn` and `CombineFcn`, checks the seven in-domain assertions.
TLC rejects `Both[4]` because 4 is not in the function's domain. It rejects
`TRUE @@ F` because the first argument of `@@` must be a function. In both
cases the Lean source path applies the fixed policy instead.
[Source fixture](../../../Silmaril/Logic/Temporal/TLA/DataElab/TLC/Fixtures/TLCSource.tla) · [Lean equations and audit](../../../Silmaril/Logic/Temporal/TLA/DataElab/TLC/Tests.lean) · [Pins and oracle](../../../scripts/tla-tlc/check.py) · [Fixture license](../../../Silmaril/Logic/Temporal/TLA/DataElab/TLC/Fixtures/standard/LICENSE.md) · [Pinned TLC.tla](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/TLC.tla) · [Pinned TLC overrides](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tlc2/module/TLC.java)

## Mathematics, TLC errors and executable behavior

| Situation | Mathematical definition (this slice) | Pinned TLC |
| --- | --- | --- |
| Both operands functions | `Graph.overlay`, left priority, union domain | `CombineFcn` gives the same graph on enumerable functions. |
| Non-function operand | Fixed tagged `DOMAIN`, collection and application policies. The reference leaves the value unspecified. | Error: argument of `@@` should be a function. |
| Application off the domain | Fixed `numeric .apply` policy | Error: argument not in the domain of the function. |
| Infinite or lazily represented domains | Same laws, since domains are arbitrary sets | `toFcnRcd` must enumerate the function. Otherwise TLC reports the operand as a non-function. Not tested here. |
| Key comparison across value kinds | Lean equality on tagged values | `CombineFcn` compares keys with Java value equality, which can reject incomparable kinds. Not tested or modeled here. |

These are exact mathematical statements about the definitions, not a model of
TLC. No executable `@@` is provided here. An enumerable representation would
need its own agreement theorem with `Graph.overlay`.

## Remaining row 4 work

- The other mathematical TLC operators, `Permutations` and `SortSeq`, are withheld.
  `Permutations` is written in the admitted collection syntax but has no
  checked law. `SortSeq` takes an operator argument and a `LET`-bound `CHOOSE`
  over permutations.
- `Print`, `PrintT`, `Assert`, `JavaTime`, `TLCGet`, `TLCSet`,
  `RandomElement`, `Any`, `ToString` and `TLCEval` stay at the tool boundary.
  So do configuration files and model values.
- The FiniteSets and Bags gates cover the operators listed in their own pages.
  The remaining Bags operators are listed in [Remaining Bags work](tla-bags.md#remaining-bags-work).
  Row 4 is therefore not complete for TLC or Bags.
