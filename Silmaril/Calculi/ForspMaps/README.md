# Changing a Forsp machine's alphabets and world

Use [Defs](Defs.lean) for executable maps and [Thms](Thms.lean) for their
laws. Both use the [Forsp core](../Forsp/README.md) and Lean's standard
library. The names below live in `Silmaril.Calculi.Forsp`.

`Map S D P W S' D' P' W'` takes four functions, `sym`, `data`, `prim`
and `world`. For example, `f.config c` changes the alphabets of a
running machine. It maps code and data uniformly, including improper
pairs, captured lexical histories, pending applications and every saved
frame. Binding order and pair/closure labels are unchanged. `f.result`
maps all three outcomes, including fault names and the store returned on
failure. A world is opaque to the evaluator. Its internal contents are
translated only as specified by `f.world`.

## Proof obligations

For `hr : f.Respects r t`, show that `f.sym` is injective, sends
`r.quote` to `t.quote`, and that allocation at `f.world w` produces
the same label and the image of the successor world at `w`.
`lookup_env` needs only symbol injectivity, even with repeated keys.
`pushName_map` and `popName_map` help discharge handler obligations.

For source and target primitive relations `a` and `b`, choose the laws
for the direction needed. A reply includes a control action and a store.

| Law on replies to mapped requests | Consequence |
| --- | --- |
| `hp : f.Preserves a b` | `hr.map_step hp`, `hr.map_runs hp`, `hr.map_within hp` and `hr.map_diverges hp` carry source executions forward. |
| `hl : f.Lifts a b` | `hr.lift_step hl`, `hr.lift_runs hl` and `hr.lift_within hl` produce source witnesses for arbitrary target results. `hr.lift_diverges hl` lifts an infinite path. |
| Both | `step_image`, `runs_image` and `within_image` identify the target outcomes with the image of the source outcomes. `stuck_iff` and `diverges_iff` hold. |
| Both and injectivity of `f.result` | `step_iff`, `runs_iff` and `within_iff` reflect a specified source outcome. `result_injective` suffices when all four functions are injective. |

The image laws allow different source results to coincide after mapping.
Checking only replies already in the image could miss a target branch
that leaves it. `Lifts` quantifies over **every** target reply at each
mapped input. These laws allow partial and nondeterministic relations.
Exact costs in `Runs` and budgets in `Within` are unchanged. Divergence
means existence of one infinite path. Lifting such a path uses choice.

For total handlers `h` and `j`, prove `hh : f.Commutes h j` by showing
`j (f.prim p) (f.store st) = f.reply (h p st)`. This gives both laws
for their graphs and the following equation at **every** budget.

```lean
module
public import Silmaril.Calculi.ForspMaps.Thms
open Silmaril.Calculi.Forsp

example {S D P W T A Q X : Type} [DecidableEq S] [DecidableEq T]
    {f : Map S D P W T A Q X} {r : Rules S W} {t : Rules T X}
    {h : ListHandler S D P W} {j : ListHandler T A Q X}
    (hr : f.Respects r t) (hh : f.Commutes h j) (n : Nat) (c : ListConfig S D P W) :
    run t j n (f.config c) = f.result (run r h n c) :=
  hr.run hh n c
```

`runArray` and `run_view` cover array execution and observable list
views of lawful storage. `CommutesM` gives the analogous equations for
`stepM`, `runM` and `runInteraction` in the same lawful monad.
`Map.id` and `g.comp f` act as identity and successive application
throughout. Each local proof obligation has an identity and composition
law. The scope is the Lean machine, with no assumptions about textual
parsing, C pointer identity or the runtime cost of mapping.

## Examples

[Examples](Examples.lean) demonstrates two ways to supply handlers.

- `tagQuote q` sends the reserved symbol to `none` wherever it occurs,
  even as quoted data or a binding key. Other symbols go to `some x`.
  `untagQuote q` is a left inverse. With any left inverse `g`,
  `f.transport g h` decodes the request, calls `h` and maps the reply.
  `tagged_run` applies this to the entire reference handler, keeping
  its object I/O world unchanged. The reference factorial proof yields
  output 120 in 607 transitions. Self-application still diverges.
  Decoding outside the image can collapse names and traverses the store
  on each request.
- `embed` also maps natural numbers into integers, adds a primitive
  and extends the allocation counter with a flag. The target implements
  both binding primitives directly. `capturedRun` checks allocation,
  shadowing, a suspended call and restoration of the caller's environment.
  `ordinaryQuote` uses the new name `some "quote"` to invoke the extra
  primitive. That program is outside the image and is checked separately.

```lean
module
meta import Silmaril.Calculi.ForspMaps.Examples
open Silmaril.Calculi.Forsp Silmaril.Calculi.Forsp.Map.Examples

#eval capturedRun 16
#eval run targetRules target 4 ordinaryQuote
```

Build from the repository root.

```sh
lake build --wfail +Silmaril.Calculi.ForspMaps.Thms +Silmaril.Calculi.ForspMaps.Examples
```

For the reserved instruction and lexical lookup, see Anthony Bonkoski's
[Forsp article](https://xorvoid.com/forsp.html) and the
[reference evaluator](https://github.com/xorvoid/forsp/blob/8b81fba32cb1036170f268f0b9131eddfdfecb65/forsp.c#L422-L532).
