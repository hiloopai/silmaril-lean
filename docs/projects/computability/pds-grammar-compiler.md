# A verified compiler for the encoded grammar, and the whole query machine

[The field schema](pds-field-schema.md) read one production by hand-wiring a number field to a
list machine. This topic replaces the hand-wiring with a **compiler** for the fixed,
non-recursive schema the grammar is built from, and uses it to compile
[the encoded query](pds-encoded-input.md) **in full** — all seven fields of
`Encode.encQuery`, with the complete-input policy — into a concrete `Turing.FinTM2`.

```
unary                     encNat
tag α β                   encState: `l` then α, or `r` then β
product α β               concatenation (encTarget / encRule / encEdge / encQuery)
list α                    encListWith: a unary count, then that many compiled α

query = list state × list unary × list rule × list edge × list state × state × list unary
rule  = unary × unary × list target        target = unary × list unary
edge  = state × unary × list state         state  = tag unary unary
```

[`Grammar.Defs`](../../../Silmaril/Computability/Pds/Grammar/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Grammar/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Grammar/Examples.lean)

## What a compiled field is

```lean
structure Field (Λ : Type) (α : Type) where
  spec : List Bool → Option (α × List Bool)   -- what it reads
  enc : α → List Bool                         -- the encoder the spec inverts
  cost : α → Nat                              -- its exact transition count
  entry exit : Λ                              -- its labels
  uses : Ctr → Bool                           -- the counter stacks it touches

structure Valid (M : Λ → TM2.Stmt alph Λ St) (F : Field Λ α) : Prop where
  sound   : ∀ a bs rest, F.spec bs = some (a, rest) → bs = F.enc a ++ rest
  cost_le : ∀ a, F.cost a ≤ 2 * (F.enc a).length
  run     : ∀ a bs rest o cs, F.spec bs = some (a, rest) →
              (∀ d, F.uses d = true → cs d = []) →
              RunsTo M (F.cost a) (cfg .start F.entry bs o cs)
                (cfg .start F.exit rest ((F.enc a).reverse ++ o) cs)
  rej     : ∀ bs o cs, F.spec bs = none → (∀ d, F.uses d = true → cs d = []) →
              ∃ j …, j ≤ 2 * bs.length + 2 ∧
                RunsTo M j (cfg .start F.entry bs o cs) (hlt .reject …)
```

The data is in the header; validity is carried across each combinator by a theorem. `run` is
the composition interface: a field runs to its **exit label in state `start`** — the state the
next field's theorems assume — leaves the suffix unread, and gives every counter back as it
found it.

**Counters.** A list's loop ends when its counter is empty, so nested lists must not share
one. The schema is fixed and shallow, so a finite family suffices: **three** for the whole
query grammar — the query's own lists on `c0`, a rule's target list and an edge's obligation
list on `c1`, a target's push word on `c2`. `Field.uses` records them, `listF_valid` requires
`E.uses d = false` for its own counter, and every `run` preserves all counters. That is the
entire frame discipline — no dynamic counter-frame invariant, and each side condition is
`decide`.

**Output.** Each field echoes the bits it consumes onto the output stack inside the consuming
transition, so a run leaves exactly `(enc a).reverse ++ o`; with `Valid.sound` that is a
proved denotation.

## The query machine

The labels are indexed by **site** — a number field has two, a tag pair two, a list three, and
there is one finish, sixty-two in all — and the wiring is four functions:

```lean
def numCont : NumSite → QLbl          -- where each number field continues
def tagBranch : TagSite → QLbl        -- the field a tag enters
def lstCtr : ListSite → Ctr           -- a list's counter
def lstElem : ListSite → QLbl         -- a list's element
def lstCont : ListSite → QLbl         -- a list's continuation

def queryProgram : QLbl → TM2.Stmt alph QLbl St
  | .num i .p1 => pairFirst (.num i .p2)
  | .num i .p2 => numSecond (.num i .p1) (numCont i)
  | .tag i .p1 => pairFirst (.tag i .p2)
  | .tag i .p2 => tagSecond (tagBranch i) (tagBranch i)
  | .lst i .l1 => pairFirst (.lst i .l2)
  | .lst i .l2 => numSecondCtr (lstCtr i) (.lst i .l1) (.lst i .loop)
  | .lst i .loop => loopCtr (lstCtr i) (lstElem i) (lstCont i)
  | .done => finishStmt
```

so the grammar is **data**, the program is seven clauses, and `fQuery` is the shape written
once more as a `Field`. `finishStmt` pops the input once: empty accepts, anything left
rejects — the complete-input policy `Encode.decQuery` demands.

## What is proved

| | |
| --- | --- |
| `unaryF_valid`, `tagF_valid`, `prodF_valid`, `listF_valid` | the four shapes, the last a counted list over an **arbitrary compiled element** |
| `fQuery_valid_of` | **the whole query production is valid for any machine that reads the query** — it may differ only at the finish |
| `queryReader_decides` | the query machine halts within **2 · \|bits\| + 2** transitions on every bit string and accepts **iff** the bits are a complete query encoding |
| `queryReader_output` | on acceptance the output stack is the **whole input, reversed**, the input stack is empty and every counter is empty |
| `agree_query` | the compiled specification agrees with the seven-fold product of `Encode`'s own component decoders, through the two-bits-per-token coding |
| `decQuery_D` | `Encode.decQuery` **is** that seven-fold product plus the end-of-input check |
| `queryLang_tokensBits` | on coded token strings the machine's language is exactly `Encode.decQuery`'s domain |
| `specQuery_decQuery` | **exact semantic agreement**: the tuple read, translated by `toQuery`, is the query `decQuery` returns |
| `queryReader_encQuery` | every encoded query is read, in exactly `costQueryB t + 1` transitions, and the tuple read denotes that query |
| `queryReader_hook` | the validation hook (below) |
| `ruleReader_decides`, `stateReader_decides` | the same for the standalone rule and state machines |

The correspondence composes exactly like the shape: `agree_prod`, `agree_list`,
`agree_num`/`agree_state` are applied along the grammar, and `decListWith_map`,
`decTarget_D`, `decRule_D`, `decEdge_D` carry `Encode`'s hand-written decoders onto the
products.

## The output and frame interface a validation machine consumes

```lean
def ReadsQuery (M : QLbl → TM2.Stmt alph QLbl St) : Prop :=
  ∀ l, l ≠ QLbl.done → M l = queryProgram l

theorem queryReader_hook (hM : ReadsQuery M) (h : specQuery bs = some (t, [])) :
    RunsTo M (costQueryB t) (cfg .start (QLbl.lst .states .l1) bs [] noCtr)
      (cfg .start QLbl.done [] bs.reverse noCtr)
```

A machine that keeps the grammar's clauses and replaces only the finish **inherits the whole
decoder**: on a complete encoding it reaches `QLbl.done` in exactly `costQueryB t`
transitions, in state `start`, with

* the **input stack empty** — the encoding is fully consumed,
* the **output stack holding the encoding reversed** — `bs.reverse`, on the alphabet `Bool`,
* **every counter empty** — `c0`, `c1` and `c2` are available again.

That is a complete handover: a validation stage starts from a known configuration with the
encoding on a work stack and three free counters, and `Valid.sound` says the output reversed
is a string the decoder maps back to the tuple it read, so the same compiled fields can be
re-run over it.

## Syntax is not validation

The machine decides **syntactic decodability** — `Encode.decQuery` — and nothing more.
[The encoded checker](pds-encoded-checker.md) adds strictly stronger semantic conditions:
`Query.wellFormed` (edges deduplicated, every edge drawn from the declared states and letters
with a canonical obligation list, every rule's source and popped symbol declared) and the
solver's side conditions (rule target roots and the queried root in scope, no root targets).
A query can decode perfectly and fail those: `Examples` exhibits one whose edge source state
was never declared — `queryLang` accepts its encoding, `Query.wellFormed` rejects it. **This
topic does not validate, does not check well-formedness, and does not decide reachability.**

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Grammar/Examples.lean) runs the real
`Turing.TM2` step function in the kernel. A complete query — two declared states, a letter, a
rule with a nested target and push word, an edge with an obligation state, a final state, the
queried state and stack — is **39 tokens, 78 bits** of `Encode.encQuery`; the machine accepts
in exactly **98** transitions, the output stack is the input reversed, the input stack and all
three counters are empty, a ninety-ninth transition is unavailable, and the proved bound is
158. The tuple read maps to the query itself under `toQuery`, which is what
`Encode.decQuery` returns. A second query — two rules, the first with two targets, the first
of those with a two-symbol push word — has **all three counters loaded at once** fifty-one
transitions in (one rule, one target, two symbols pending), and is read in exactly **138**
transitions. A 77-bit prefix, two trailing bits (read, then rejected at the finish), a single
bit, the empty string and a letters list where states were expected are all rejected.

## What is still missing

1. **Validation and the solver as machines.** [The work stacks](pds-work-stacks.md) take the
   first step: machine operations for copying tallies, comparing serialized indices and
   scanning a declared list, and a validator that decides the root-scope conjunct with a
   quadratic bound. The rest of `Checker.valid` and the saturation solver are still only Lean
   functions.
2. **The number-to-word adapter.** `Complexity.InputEncoding` turns a *number* into a word;
   the machine here is initialized from a bit list, which is what `Turing.initList` provides.
   Making a token string the `word` of a number still needs a sentinel or an explicit word
   encoding, as named in [the bit stage](pds-bit-stage.md).
3. **Fuel arithmetic, allocation and simulation overhead**, and a **charged clock**:
   `Complexity.EXPTIME` is `HasTimeDecider .exponential`, which needs a `Program` plus a
   `PolynomialClock` bounding its steps on every input. Open.

**No complexity-class claim, no validation claim, no reachability claim.** The query grammar
is read by a verified machine with an observation equivalence, exact costs and a linear bound;
that is all.

## Kept separate

Classical and generalized APDA normalization, conjunctive grammars and the
pushdown-to-grammar reverse are untouched.
