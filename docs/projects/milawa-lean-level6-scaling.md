# Checked recipe reuse through Level 6 fidelity

The linked Lean replay accepts the exact **8,556** fidelity VERIFY with
Level 5 active. It extends the [#6427 checked boundary][parent] at
8,304 with all 252 intervening records in order. The opt-in mode ends at
fidelity. The [#6402 reconstruction][reference] supplies the source
bytes independently of the standalone verdict. The repaired stream
retains the two explicit changes at 5,722–5,723. The literal stream fails
opening the first of those paths.

## Proof checking

The 26 Level 2 propositional recipes use whole-formula variables. The
checker validates each primitive and its ordered operands on those
patterns once per catalog. It also checks that every variable introduced
by a step is within the scope of its inputs and the rule's supplied
formulas. In each concrete application, the original recognizer checks
the result, ordered premises, repeated variables, extras, and the
arities of supplied formulas. Premise arities follow from the preceding
checked graph nodes.

The Lean proof lifts each symbolic step to the original primitive
checker under exact concrete bindings. It establishes that the original
recipe checks at the same conclusion. The graph soundness theorem
then derives a baseline witness for each root in the same context. A
missing symbolic certificate uses the existing concrete recipe checker.
[Symbolic check and theorem](../../opt-in/milawa/Silmaril/Logic/Milawa/Level2/Recipe/Thms.lean)

Repeated axiom and theorem leaves share the original leaf check in one
DAG invocation. The key is the kind and the exact formula. A dependent
map associates each key with evidence of a successful check in the
fixed context and arity table. Structural equality decides hits after
hash lookup. Forward references, extras on facts, substitutions and
other methods continue through their own checks. Fresh invocations
begin with empty caches. [Graph checker](../../opt-in/milawa/Silmaril/Logic/Milawa/Level2/Dag/Defs.lean)
· [Derivability](../../opt-in/milawa/Silmaril/Logic/Milawa/Level2/Dag/Thms.lean)

## Exact proofs and profile

| Event | Command SHA-256 with LF | Proof SHA-256 |
| --- | --- | --- |
| 8,305 | `f8266e1940857d1dc9c91f81503ea5faf7762b2cd60f4cc0570acfabad06b997` | `240c3e353616f63c4783ebfe66e67668bcdf0f054062a392a30ed1e3dab969f2` |
| 8,308 | `9ee3f374a2afa13b093d14674c41ff37ebb3ef7f210a5353620b66f5fac993a8` | `e4763a5bbdd508e674f4c149a40836bbc71cbe4137323496ad4be13a6f3859c7` |
| 8,556 | `47a6e63cb2840e94413013ee69ce8c6ef34a0b705aefb9a681e77edf417cb9d9` | `2c5e7529e33dfcce4a6dfb7e48bacd92cfc0f3e3874422734b9ba3df21bb2fcf` |

The following isolated profiles count structurally identical nodes after
remapping earlier duplicate operands. The duplicate census excludes
nodes with typed extras. RSS is the process snapshot after each phase.

| Phase | 8,305 nodes | Duplicates | RSS (KiB) | 8,308 nodes | Duplicates | RSS (KiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Source decode | 278,465 | 0 | 4,639,344 | 436,023 | 0 | 12,489,728 |
| Level 5 | 613,317 | 75,342 | 4,650,352 | 741,984 | 60,356 | 12,505,408 |
| Level 4 | 1,385,603 | 156,627 | 4,694,960 | 1,952,139 | 214,305 | 12,541,568 |
| Baseline graph | 3,793,277 | 1,611,701 | 5,130,096 | 5,809,818 | capped | 14,868,652 |

The 8,308 full baseline duplicate census hit its 300 s cap. A separate
exact scan of the fact cache completed on both graphs. Event 8,305 has
270,601 fact uses and 165 distinct checked keys. Event 8,308 has 322,089
uses and 176 distinct keys. The checker keeps the same explicit graph
nodes and shares the repeated checks inside baseline validation.

On the first 100,000 baseline nodes, symbolic checking
alone reduced 8,305 from 35.47 s to 3.20 s and 8,308 from 64.74 s to
3.60 s. The Level 2 recipe portion fell from 31.74 s to 0.62 s and from
61.37 s to 1.57 s. These samples use the projected context.

| Event | #6427 | Symbolic recipes only | Symbolic recipes and fact cache | Final peak RSS |
| --- | --- | ---: | ---: | ---: |
| 8,305 | 480 s cap | 147.77 s | 72.89 s | 5,205,504 KiB |
| 8,308 | 12 GiB address-space exhaustion | 239.24 s | 152.87 s | 15,013,344 KiB |

Both final checks retain the 480 s wall guard. Event 8,305 and the
other ranges keep a 12 GiB address-space cap. Event 8,308 uses 24 GiB.
Its existing decoder reached 15,037,520 KiB virtual size by the end of
decoding, and the baseline graph phase reached 19,232,144 KiB.

## Ordered replay

The bounded run reuses the checked 8,099 Level 5 installation and
#6427's contiguous accepted history through 8,304. The driver projects
an exact candidate input for each later range from the ordered
headers. Each successful range compares the full resulting arities,
axioms, theorems, definitions and model flags with the next projection.
Only the contiguous chain of matching boundaries supplies ordered
evidence. This links the ranges through 8,555 to the 8,556 fidelity
VERIFY. The latter checked in 20 ms inside a 2.70 s isolated process
whose input is now linked. The public sequential CLI starts from the
seed. [Pinned inherited history][parent]

Set `milawa` to the pinned ACL2 tree and `audit4`, `audit5`, `audit6` to the
local audited outputs named in the [replay guide][parent].

```sh
lake --no-cache build --wfail SilmarilMilawa milawa-admission
python3 -I tools/milawa/check_level2.py --milawa-dir "$milawa"
python3 -I tools/milawa/check_level3.py "$milawa"
python3 -I tools/milawa/check_level4.py "$milawa" "$audit4"
python3 -I tools/milawa/check_level5.py "$milawa" "$audit4" "$audit5"
python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
  --level4-audit "$audit4" --level5-audit "$audit5" --level6-audit "$audit6" \
  --level6-through 8556
```

The warnings-strict build and all four differential suites passed.
Mutations exercise a recipe with an unavailable child or out-of-scope
variable, an exact hash collision with an unproved theorem, changed
fact kind and context, substitutions on a leaf and a forward edge.
The derivability and certified recipe theorems report only `propext`,
`Classical.choice` and `Quot.sound`. The 120 s repository-wide check
reached dependency compilation before its cap.

[parent]: https://github.com/hiloopai/silmaril-lean/blob/43a6191b8c8d0f33576ad6c9cfbb8668c491d561/docs/projects/milawa-lean-level6-fidelity.md
[reference]: https://github.com/hiloopai/silmaril-lean/blob/4094f3f1e83b742565f24513033d95121b9467f4/docs/projects/milawa-level6-switch.md
