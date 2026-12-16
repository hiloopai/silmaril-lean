# Partial triples and deadlock at e62cbca4

[Neel Krishnaswami][credit], *ssa-v2*,
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`.
**Decision 67** in `lab-assertions-fork.md` §9 adopts validity on
runs (R) for partial triples. Thread-by-thread safety (S) stays a
sufficient proof method. The choice of meaning precedes the change
of calculus. At this revision `LeS` still requires S on both sides
and compares four observations. `ShowsStuckS` is separate.

## Which postconditions survive refinement?

[Invariant safety §§1, 4](refinement-a2ebf544.md#h1h4-on-the-released-domain)
labels the tests H1–H4. A run starts in any fitting table and named
environment at any reservation extending the given set D. D supports
the initial tree. At each reachable state require no local fault, only
the principal thread's results in the outbox, and the return post at
that state's known set. A principal stop must satisfy the stop post.
A stop can deposit a part that another thread later takes.

| Test | What is justified |
| --- | --- |
| H1 · What counts as a stop? | The written R checks a **past** stop at the **current** known set. [Outbox.Valid](outbox.md) checks the live node at every larger reservation. A stop event and a final table entry are different observations. |
| H2 · S implies R | Both posts may grow as names become known. Without a restriction even immediate return fails for a post demanding the initial count of names. |
| H3 · Transfer from the upper program | On the released order use a fixed return post, or W1 and independence from private names outside D and the returned pair's support. Require a growing stop post. The lower program's S supplies fault freedom, exclusion of other results and the stop guarantee. |
| H4 · Standard N5 | With both fork annotations `l ↦ −`, actual runs preserve `l ↦ 0`. S demands that the exit accept **every** singleton value there. Changing both annotations to `l ↦ 0` repairs S at the same erased tree. |

For ordinary calculus exits, `PostL` is fixed. For general indexed
posts, monotonicity alone cannot give H3. See the
[private-name tests](refinement-a2ebf544.md#testing-a-knowledge-indexed-post).
The environment can take a value and part from the outbox without
learning the final private reservation.

## What changed in the source

Ten of the 45 notes change since [a2ebf544](refinement-a2ebf544.md).
The concurrent directory contains all but the decision record.

| Notes | Change |
| --- | --- |
| `refinement.md` §§4.9–12, `invariant-safety.md` §3.2, `../lab-assertions-fork.md` §9 | G1–G4 reach Lean. Local faults and the implementation plan for decision 67 follow. |
| `ra/cas.md` §§5.3, 7.5, 8–9, `ra/README.md` | Tree relabelling, the ghost signature, and a counter that takes a nonempty resource. |
| `signature-proposal.md` §1.7, `bridge.md`, `lean.md`, `safety.md`, `README.md` | B1 gives `Sig.Des`. B2 factors `Ref.Interpretation` out of the model and `ThrNames` out of the thread model. Transport along an equivalence uses `TransportMap`. The machine is still present in the effect algebra here. |

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
