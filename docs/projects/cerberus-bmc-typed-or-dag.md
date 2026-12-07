# Typed transport for the writable-global reader's later VC query

The standalone opt-in prototype compares the **live installed later query** in the pinned Cerberus `read_g` fixture with Z3 proof generation off and on. It does not consume a Z3 proof or check UNSAT. It is separate from the null-proof, retained-model, and lifetime overlays.

## Reproduce

Use the [pinned build instructions](cerberus-bmc-upstream-global-reader.md#reproduce) for Cerberus `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`, OCaml 4.14.1, and Z3 4.13.3. Apply [post-pop-vc-v1.patch](../../tools/cerberus-bmc/post-pop-vc-v1.patch), then [typed-or-dag-v1.patch](../../tools/cerberus-bmc/typed-or-dag-v1.patch). Do not co-apply the proof-node or lifetime overlays. Leave other capture flags unset. With `checkout`, `repo` and `out` absolute, run:

```sh
export CERB_INSTALL_PREFIX="$checkout/_build/install/default"
for mode in 0 1; do
  mkdir "$out/$mode"  # start with fresh directories
  (
    cd "$out/$mode"
    export SILMARIL_BMC_TYPED_OR_DAG="$PWD/typed.dag"
    export SILMARIL_BMC_TYPED_OR_DAG_PROOF="$mode"
    "$CERB_INSTALL_PREFIX/bin/cerberus-bmc" --nolibc --bmc=true --bmc-mode=c \
      --bmc_seq=false --bmc_conc=true --bmc_fn=read_g --bmc_max_depth=3 \
      --bmc_all_execs=true --bmc_output_model=true --bmc_debug=6 \
      --bmc-cat="$checkout/runtime/bmc/rc11.cat" \
      "$repo/tests/cerberus/fixtures/global-reader-branch.c"
  )
done
python3 "$repo/tools/cerberus-bmc/check-typed-or-dag.py" "$out/0/typed.dag" "$out/1/typed.dag"
python3 "$repo/tools/cerberus-bmc/test-typed-or-dag.py" "$out/0/typed.dag" "$out/1/typed.dag"
```

The mode variable alone does not enable proof generation. With capture unset, this overlay does not run a traversal or change the defaults. Capture runs just before the original later check. The same-context observer checks every restored prefix root by AST identity, the single appended tracking implication, and a fresh read of the whole ordered queue; earlier tracked inputs must be absent. The effective tracker must be the actual Boolean constant in that wrapper, not a model read or guessed literal. `typed.dag.install` is the unchanged portable install slice, not the structural comparison input.

## Wire and trust boundary

The observer reads live typed Z3 ASTs, not pretty-printed SMT-LIB. Packet-local node references are dense topological indices; process-local AST IDs only memoize traversal, and are checked against live identity on lookup. The offline checker interns two packets into a common structural table using complete keys (including child order), not their original IDs or a digest. It compares the declaration profiles reachable from the queue and tracker, including **all constructor/recognizer/accessor slots of every reached datatype**. It makes no claim about unused declarations elsewhere in the context.

- Datatype sort names identify unambiguous live sort declarations. A constructor or recognizer is keyed by datatype and constructor ordinal; an accessor also uses its field ordinal. The declaration manifest contains field sorts and preserves ordinal order, including recursive sorts. Each used role is bound by equality with the declaration exposed by Z3's datatype API. Repeated accessor names are not conflated: for example, `Loaded_Int`'s two `get_Int` fields have different constructor ordinals and return `Int` and `Ctype` respectively.
- Uninterpreted function and constant references include name, ordered domain sorts and range. Builtin references include a whitelisted operation and its type profile; integer literals carry exact integers. Array sorts are restricted to unary arrays. Ambiguous keys, unknown operator/parameter/AST/sort kinds, unsorted applications and malformed or unreachable references reject. There is no opaque-term escape hatch.
- The checker validates **all 1,316 positions** and the tracker, and permits only a permutation of the immediate, already-matched Boolean children of `or` at the nine known positions. It compares multisets, preserving multiplicity, not merely membership. The installed implication itself and every other root match structurally. The tracker also matches separately as the single effective assumption.

With proof generation enabled, the changes are at zero-based slots **94, 96, 103, 109, 141, 143, 147, 151, 153**. The other **1,307** slots match exactly under the typed structural keys, as do the declaration profiles and tracker `negated_vcs!191`. Both modes reproduced the DAG byte for byte on a second replay; the disabled DAG SHA-256 is `fe6f07af6fe5a3375cfb4afc94b64b03dfac93a96d6025f733d8906b94a523a7` and the enabled DAG SHA-256 is `67f931f46a556dc31c1170c394a68098450533615587dc87860271d8398a3e81`. Controls on the live captures reject a same-spelling wrong accessor, a well-typed wrong PNVI recognizer, a wrong Boolean tracker (substituted in both tracker and wrapper), a dropped or replaced non-duplicate disjunct, an opaque node, and a self-reference.

The semantic step is disjunction invariance under a permutation of the same typed children (`List.Perm.any_eq` in Lean), under a shared interpretation. This draft's native projection and Python structural checker are **not kernel-verified**. The result is a prototype join of the two observed installed queries, not a proof of correct C translation or simplification, a check of the native proof, or verified UNSAT.
