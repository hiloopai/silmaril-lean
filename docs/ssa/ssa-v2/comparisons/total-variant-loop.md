# O1 · Choosing one total tree across loop iterations

[**Neel Krishnaswami**][notice] asks in *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.4–4, revision
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`, whether a loop can have
one total upper tree when the bounds on its body depend on a ghost
variant. The [unrestricted uniform rule fails](uniform-total.md).
**In the standard SC model, covering the initial inputs and each
union of smaller inputs suffices.** The covering variant may differ
from the actual variant. These independent Silmaril proofs leave the
syntax, machine, five observations and total triple unchanged.

## Apply the rule to a fixed label

Import [`Silmaril.SSA.VariantLoop.Rule.Thms`][api]. In
`SSA.Pool.VariantLoop`, use `fix_std` with a well-founded,
permutation-invariant relation `r` and the two [uniform premises][bounds].

- The exit handler `a` takes record `H` to `F`.
- The weakened body `b.wkG` takes `V` to `H.wk` on exit or
  `V.lower r hr` on feedback. Its upper tree may vary with the ghost.

Fix an environment γ. Write J(n, x) for the holdings admitted by
`V.at (γ, n) x`. Supply **some** set C of indices for this environment.
Check the three fields of [`Cover`][defs].

| Field | Quantifiers |
| --- | --- |
| `known` | For every n in C, the names of n occur in γ. Variants outside C can have arbitrary names. |
| `entry` | For each argument x with any inputs, **one** n in C covers the entire union of J(m, x) over all m. |
| `feedback` | For every n in C and feedback value y, choose t in C. For **every** m with r(m, n) and **every** holding q in J(m, y), require r(t, n) and q in J(t, y). When the union is empty, t can be n. |

The conclusion is `TotalBounds.Lab F (.fix a b) V.ex`. At each γ and
argument x, **one** upper tree works for all admitted holdings q and
all reservations containing the names of γ, x and the physical part
of q. It bounds the subject by `LeRet` on that part and satisfies
`SafePT` at **every** ceiling and lockset allowed by the obligation
token of q. This is the total-bound component of the semantic rule.
For the effect component, also supply `CEffLabR` for the handler and
weakened body. [`valid_lab` and `fix_effect`][effects] recover partial
run validity from the body bound and apply Krishnaswami’s existing
[`CEffLabR.fixTotal`][effectrule]. This step needs no coverage. The
client checks the subject’s effects in both two-round examples.
These are semantic results. Syntactic derivability is a separate question.

## How the witness is constructed

1. [`supports_upper` and `family`][selection] recover the supports
   from the uniform premises. Freshen one admitted holding away from
   itself outside the public and argument names. The same upper tree
   is supported at both reservations, hence at their intersection.
   Choose a representative per argument orbit and transport its tree.
   A permutation fixing a standard argument fixes every name in it
   individually (`rigid_std_lab`), so the transport is unambiguous.
2. [Restrict the variant to C][construction]. Feedback coverage preserves
   the full lower post, even for private witnesses. The set of possible
   covering indices is unchanged by renaming the argument while fixing γ.
3. [`Plan.tree`][defs] binds the upper bodies by well-founded recursion.
   [`Plan.bound`][loop] excludes the nondecreasing branch on admitted
   feedback. [Sequencing][bind] transports the intermediate post through
   the run order and checks the continuation at every resulting holding.

`fix_covered` works for other machines with W1, equivariance, no
invention, locality and rigid handler and loop arguments. `fix_on`
works on any subset covered by one initial index. `fix_pointwise`
allows that initial index to depend on the holding, **still assuming
uniform round and handler premises**. General composition from
pointwise premises remains open. For explicit supported upper bodies,
`Plan.uniform` allows extra reserved names in individual round proofs.
`countdown_covers` uses n − 1 for nested natural-number slices.

## Test the two choices separately

The [examples][examples] and [client][client] use a whole level-zero
lock at ceilings one and two. The two-round label first feeds back
and then exits. Its denotation at the first phase is immediate return.

| Case | Checked result |
| --- | --- |
| Overlapping inputs | `Example.cover` uses numerals 0, 1 and 2 even though private names also represent rank 1. At rank 1 the higher ceiling already holds level zero. Rank 2 admits both ceilings. `tree_begin` and `common` compute and certify a single release–acquire–return tree. `not_self` excludes immediate return as its own bound. |
| No common initial index | In the one-round counterexample, `one_round_feedback` proves the feedback test and `one_round_no_entry` excludes the initial test for distinct tokens. The client obtains a pointwise bound alongside the uniform refutation. |
| No common feedback index | `Example.Split.entry_two` covers the entire **first-phase** input with rank 2. The first round sends both holdings to the same argument. Ranks 0 and 1 separate them there. `no_feedback` excludes even a nondecreasing cover. `no_bound` excludes **every** uniform witness at the first phase with initial rank fixed. |

In the last case both initial locksets are empty. The exit demands
level zero only at ceiling one. The [one-round impossibility proof][negative]
rules out any common tree with these incompatible exit locksets.
The negative examples admit fitting pools but violate `HeldInv`.
They do not refute a rule restricted to compatible holdings.
Coverage is a sufficient test. Its failure alone is no refutation.

## Reproduce

```sh
m=Silmaril.SSA.VariantLoop.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/VariantLoop.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 VariantLoop
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/VariantLoop/Rule/Thms.lean
[bounds]: ../../../../Silmaril/SSA/UniformTotal/Defs.lean
[defs]: ../../../../Silmaril/SSA/VariantLoop/Defs.lean
[selection]: ../../../../Silmaril/Proofs/SSA/VariantLoop/Selection.lean
[construction]: ../../../../Silmaril/Proofs/SSA/VariantLoop/Cover.lean
[loop]: ../../../../Silmaril/Proofs/SSA/VariantLoop/Loop.lean
[bind]: ../../../../Silmaril/Proofs/SSA/VariantLoop/Bind.lean
[examples]: ../../../../Silmaril/SSA/VariantLoop/Example/Thms.lean
[client]: ../../../../tests/ssa/VariantLoop.lean
[negative]: ../../../../Silmaril/SSA/UniformTotal/Example/Thms.lean
[effects]: ../../../../Silmaril/SSA/VariantLoop/Effects/Thms.lean
[effectrule]: ../../../../Silmaril/SSA/KrishnaswamiDetRuns/Conc/EffOrderFix/Thms.lean
