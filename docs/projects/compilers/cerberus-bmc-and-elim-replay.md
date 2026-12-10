# One rooted internal proof edge: `and-elim`

The pinned writable-global `read_g` proof has one `and-elim` whose immediate parent is a replayed `asserted` node. The other two `and-elim` nodes depend on unchecked `mp` steps. No `unit-resolution` node in the live scan had only asserted proof parents, so this slice does not admit a theory lemma, hypothesis or opaque clause just to root a unit-resolution step.

## Reproduce

Use the [asserted replay instructions](cerberus-bmc-asserted-replay.md), applying [typed-or-and-elim-v1.patch](../../../tools/cerberus-bmc/typed-or-and-elim-v1.patch) after `typed-or-asserted-v1.patch`. Set `SILMARIL_BMC_TYPED_OR_AND_ELIM=1` in addition to the asserted co-capture flags. This adds a fourth component to the bundle (v3). With the new flag unset, the v2 bundle reproduces unchanged. There is no separate check or proof lookup.

```sh
python3 tools/cerberus-bmc/split-typed-or-proof-bundle.py \
  "$out/1/typed.dag.bundle" "$out/1/packet.dag" "$out/1/later.z3-proof" \
  "$out/1/asserted.sexp" "$out/1/and-elim.sexp"
lake build --wfail +tests.cerberus.BmcAndElim +tests.cerberus.BmcAsserted
lake env lean -DwarningAsError=true --run tools/cerberus-bmc/CheckAndElim.lean \
  "$out/1/packet.dag" "$out/1/asserted.sexp" "$out/1/and-elim.sexp"
```

## The actual live edge

Proof node **703** has one parent, proof node **704** (`asserted`, installed slot **157**). The parent concludes typed reference **536**, whose actual `and` children are **533** and **535**. The result is child index **1**, reference **535**, a Boolean equality between `Loaded_Int` operands. These are receipt-local proof and term ordinals from one invocation, not Z3 allocation IDs. The native observer requires `OP_PR_AND_ELIM`, the actual asserted parent already in the leaf projection, and exact AST equality to the selected child of the `OP_AND` parent conclusion. It does not rederive or admit other nodes. Native capture is still the attribution boundary.

Lean reruns the asserted projection checker, finds that exact checked parent, checks the same typed parent and result references, and validates the operand index against the expanded Boolean conjunction. The generic `AndElim.operand_sound` proves conjunction elimination without reference to the fixture. For the accepted edge, `AndElim.validate_sound` applies that rule to the checked parent under the installed Boolean inputs and effective tracker assumptions. Conjunctions have recursive Boolean semantics; other complete typed terms are valued consistently. The equality conclusion is not assumed as another input, and the theorem does not appeal to a proof of the equality's internal datatype semantics.

Two live v3 bundles reproduced SHA-256 `f2a6d42b3278793d2a2ce28437cc16131a96f6c326585f0848648cc2969e1d3a`. The extracted edge hash is `d4fc2401c765155344ed7dc61cf2e87c19a0c905b1ac4800e1a391a039188092`. Lean accepted this real edge and rejected substituting a different checked parent, an unreplayed parent, an in-packet wrong conclusion, a wrong operand, or an unsupported rule. The other 1,230 proof nodes—especially theory lemmas and scoped discharge—remain outside this replay. **No verified UNSAT.**
