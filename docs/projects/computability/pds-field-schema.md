# Sequencing compiled fields, and a real production of the grammar

[The list stage](pds-list-stage.md) built one length-prefixed field machine and the
label-lifting construction that embeds a stage into a larger machine, and left two things
open: **observation equivalence** for the field machine (it was proved to accept when the
specification succeeds and to always halt, but not to accept *only* then), and a step toward
the actual decoder rather than another isolated reader. This topic closes the first and takes
the second: the machine here reads

```
encTarget tg = encNat tg.location ++ encListWith encNat tg.push
```

which is `Encode.decTarget` — an **actual production** of
[the encoded grammar](pds-encoded-checker.md) — by sequencing a compiled number field with
the list-field machine, reused as a black box.

[`Schema.Defs`](../../../Silmaril/Computability/Pds/Schema/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Schema/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Schema/Examples.lean) ·
[`ListStage.Thms`](../../../Silmaril/Computability/Pds/ListStage/Thms.lean)

## Observation equivalence for the field machine

```
theorem halt_unique (hk : runSteps M k c = some h) (hh : Halted M h)
    (hk' : runSteps M k' c = some h') (hh' : Halted M h') : h = h' ∧ k = k'

theorem listReader_decides (bs : List Bool) :
    ∃ k h, k ≤ 4 * bs.length + 1 ∧ runSteps listProgram k (cfg .start .len1 bs [] []) = some h ∧
      Halted listProgram h ∧
      (accepts h = true ↔ (decListBits bs).isSome = true) ∧
      (∀ ms rest, decListBits bs = some (ms, rest) →
        h = hlt .accept rest (framed ms) [] ∧ k = listCost ms)
```

The route is the one a decomposition at the control continuations suggests, without an
interpreter: `halt_unique` says a run reaches **at most one** halted configuration at one step
count — machine runs are deterministic — so a success theorem and a rejection theorem cannot
be about different halts. The rejection side is proved where the specification fails:

| | |
| --- | --- |
| `num_fail_cnt`, `num_fail_out` | a number stage whose specification fails halts in `reject`, at either instantiation, by length-bounded induction |
| `loop_fail` | if the elements fail to decode, the loop rejects: the well-formed ones run to the continuation and the failing one is dispatched |
| `listReader_reject` | the field machine halts in `reject` whenever `decListBits` fails |

Nothing about the machine or its bound changed: `listReader_decides` **reuses** the uniform
`4 · |bits| + 1` halting theorem and the exact `listCost ms` success run, and adds the
equivalence. On success the whole observation is pinned: the accepting state, `framed ms` on
the output stack, the unread suffix on the input stack, an empty work stack, and the exact
step count.

## The typed interface, and what is verified of it

A field compiler for this grammar needs shapes

```
unary                     -- encNat
list α                    -- encListWith (shape of α)
pair α β                  -- concatenation, as in encTarget / encRule / encEdge
tag α β                   -- the `l`/`r` discrimination of encState
```

and each shape should compile to a statement family over the **ambient** label type, given an
injection of its internal labels, the stack to tick, and a **continuation label**, with three
theorems: an exact-count success run to the continuation leaving a serialized output and the
suffix unread, a rejection theorem, and a linear halting bound. This topic lands that
interface for `unary`, generically, and exercises it with the list field to get
`pair unary (list unary)`:

```
def numFirstG (next : Λ) : TM2.Stmt alph Λ St
def numSecondG (tgt : Stk) (sym : alph tgt) (again : Λ) (onTerm : TM2.Stmt alph Λ St) : …
def doneWith (cont : Λ) : TM2.Stmt alph Λ St        -- push the separator, reset, go to `cont`

theorem numStage_run (h1 : M L1 = numFirstG L2)
    (h2 : M L2 = numSecondG .out .tick L1 (doneWith cont)) (m bs o c) :
    RunsTo M (2 * m + 2) (cfgG .start L1 (numBits m ++ bs) o c)
      (cfgG .start cont bs (OutSym.sep :: (List.replicate m OutSym.tick ++ o)) c)
theorem numStage_fail (h1) (h2) (h : decNatBits bs = none) (o c) :
    ∃ j …, j ≤ bs.length + 2 ∧ RunsTo M j (cfgG .start L1 bs o c) (hltG .reject …)
```

The hypotheses are discharged by `rfl` for any machine that contains the two labels
(`loc1_eq`, `loc2_eq`), and `numFirst_eq`/`numSecond_eq` record that these generic builders
**are** the list stage's, so the standalone field machine is an instance of the same
construction rather than a parallel one.

`doneWith` is the continuation convention: the separator write, the state reset and the jump
happen inside **one** transition, because `TM2.stepAux` runs a statement tree up to the first
`goto`. That is what makes sequencing free *and* lets the next field start in state `start`,
which is exactly what its own theorems assume — no adapter, no extra step, no state
renaming.

## The production machine

```
TLbl := NLbl ⊕ ListStage.Lbl
targetProgram (.inl .n1) = numFirstG (.inl .n2)
targetProgram (.inl .n2) = numSecondG .out .tick (.inl .n1) (doneWith (.inr .len1))
targetProgram (.inr l)   = Stmt.relabel Sum.inr (ListStage.listProgram l)
```

The second summand is the field program verbatim, so `Extends listProgram targetProgram
Sum.inr` is `fun _ => rfl` and `RunsTo_relabel` transfers every field theorem at **zero**
overhead: `field_run`, `field_reject` and `field_halts` are the merged field's own results,
re-stated inside the composite. The output serialization composes too — the location's ticks
and separator go down first, the field's framing on top:

```
framed push ++ (sep :: replicate location tick) = framed (location :: push)
```

| | |
| --- | --- |
| `targetReader_success` | exactly `targetCost loc push = 2 · loc + 2 + listCost push` transitions, `framed (loc :: push)` out, the unread suffix in |
| `targetReader_reject` | rejection whenever `decTargetBits` fails — at the location, or anywhere inside the field |
| `targetReader_halts` | at most `4 · |bits| + 3` transitions on **every** bit string |
| `targetReader_decides` | observation equivalence for the production: halts within the bound, accepts **iff** `decTargetBits` succeeds, and on success the halted configuration and step count are exactly as above |
| `decTargetBits_tokensBits` | the bit-level specification **is** `Encode.decTarget`, through the coding |
| `targetReader_success_initList` | the same, from the `Program` initialization path |

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Schema/Examples.lean) runs the composite
machine in the kernel. The target `⟨1, [2, 0]⟩` is eighteen bits that are literally
`tokensBits (encTarget ⟨1, [2, 0]⟩)` — checked by `decide` — and accepts in exactly **21**
transitions with `framed (1 :: [2, 0])` on the output stack, the other stacks empty, a 22nd
transition unavailable, against a bound of 75. After **four** transitions the machine sits at
`Sum.inr Lbl.len1` in state `start` with the location already serialized: the handoff, as a
computed configuration. A leading `true` rejects in two, before the field is entered. A good
location followed by a truncated prefix rejects in five with the field's pushed work tick
still present. The empty target `⟨0, []⟩` followed by the token `r` stops at the end of the
production and leaves the bits of `r` on the input stack.

## What is still missing

1. ~~**The other shapes**~~ and ~~**nested lists and the work stack**~~ — both done in
   [the grammar compiler](pds-grammar-compiler.md), which adds the tagged branch and a counted
   list over an arbitrary compiled element, with one counter stack per nesting depth, and
   instantiates the rule production (`unary × unary × list target`).
2. **The validator, the work lists and the solver core as machines**, the
   **number-to-word adapter**, **fuel arithmetic, allocation and simulation overhead**, and a
   **charged clock** (`Complexity.EXPTIME` is `HasTimeDecider .exponential`, needing a
   `Program` plus a `PolynomialClock` bounding its steps on every input): all open, as in
   [the bit stage](pds-bit-stage.md).

**No complexity-class claim, and no end-to-end claim.** One production of the grammar is read
by a verified machine with an observation equivalence and a linear bound; the query decoder
and the checker are not machines yet.

## Kept separate

Classical and generalized APDA normalization, conjunctive grammars and the
pushdown-to-grammar reverse are untouched.
