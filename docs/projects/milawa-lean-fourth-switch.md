# Opt-in Lean replay of the Level 5 switch

The repaired standalone stream reaches `VERIFY INSTALL-NEW-PROOFP-LEVEL5.PROOFP`
at 8,098 while Level 4 is active, then `SWITCH LEVEL5.PROOFP` at 8,099. Lean
rechecks that VERIFY from the checked predecessor history and installs a
restricted native Level 5 successor. The successor handles 20 of 25 new
dispatcher branches and delegates earlier methods to the existing Level 4
checker. [Checked predecessor at #6375][lean] · [Standalone reconstruction at #6258][reference]

## Exact installation and controls

| Input | SHA-256 |
| --- | --- |
| 8,098 command | `1c791dc33190c4e699014c5efd48d7c02f68366dfd149a239b1e001afeb98fe2` |
| 8,098 proof | `3ad43213a0fde654e90f7258778177870c1be947e887ee2fdf15ba7db5a08870` |
| 8,099 command | `6fc27492d70cc0a8be7eb4b6b7dce77dd4c18a61c1a1a6424047e2c4bbeef6f4` |
| 8,100 control command | `18382f67d72a65c122f9a326510b9c6ff4063e8f5c502d0e1c3d130442c48d9c` |
| 8,100 control proof | `e9fc6adf9ae5d716f23c6d162f05ff9ec261ef041fce64929301fb2b5e7bbac1` |

Command hashes include the trailing LF. The staging tool verifies the raw
Level 5 index, its proof manifest and the three complete standalone control
streams. The literal cumulative stream fails at the absent proof path at
5,722. The checked stream contains the two explicit source-context path
repairs at 5,722–5,723 and preserves the remaining commands byte for byte.
The artifacts come from pinned source reconstruction. The historical
download is unresolved. [Level 4 path audit][repairs] · [Level 5 stream and file pins][reference]

Installation matches the admitted DEFINE formals, arities and raw bodies
against 30 SHA-256-pinned records. These include all 25 recognizers and the
dispatcher (8,055), flag checker (8,060), proof delegate (8,062), list delegate
(8,064) and wrapper (8,094). Lean also builds the five entry bodies from their
constituent calls and compares their exact structure. The wrapper checks four
primitive arities, six axiom formulas and 40 theorem formulas. Its source
`MAPP` conjunct is satisfied by the typed arity table of pairs. The order of
the gate names and the formula of each gate are compared with the standalone
definitions. [DEFINE pins](../../tools/milawa/level5-definitions.tsv) · [Source dispatcher and wrapper][level5]

The negative installation uses the state at 8,097 and removes only the
fidelity VERIFY. A separate mutation shows theorem membership alone cannot
supply the receipt. The before and after controls use the **same bytes**
and the exact same post-fidelity theory. The appeal uses
`BUILD.LAMBDA-PEQUAL-BY-ARGS` with no children and extras
`(NIL (QUOTE T))`. Level 4 rejects it. The successor lowers it to reflexivity,
which checks as the baseline reflexivity axiom and a single instantiation.
The control is ephemeral. The installed history ends at 8,099.
[Switch and proof contract](../../opt-in/milawa/Silmaril/Logic/Milawa/FourthSwitch/Thms.lean)

## Native dispatch

The exact dispatcher has 25 ordered branches and fallback
`(LEVEL4.STEP-OKP X AXIOMS THMS ATBL)`. The three clause-update predicates
take only `X`. The other 22 take `X ATBL`.
[Dispatcher and recipe data](../../opt-in/milawa/Silmaril/Logic/Milawa/Level5/Generated/Defs.lean)

- Both lambda forms require a proper, unique, ordered formal list, a closed
  body with correct arities, and matching ordered equality premises. The
  disjoined form also checks one common left formula. Identical actuals
  use reflexivity with expansion for the disjoined form. Unequal actuals
  use beta reduction and dual substitution, including nested lambda binding
  and function congruence, then checked commutation and transitivity.
  [Source lambda builders][lambda]
- The sixteen IF builders and two negative aux-split builders use fixed-shape
  recipes compiled from pinned `defderiv` source. The compiler also emits
  ten internal recipes. Binding checks preserve repeated metavariables and
  premise order. Each emitted node and each returned root are checked.
  [Recipe compiler](../../tools/milawa/generate_level5.py)
- The two `RW.EQTRACE*` branches and three clause-update branches fail closed
  in the decoder and graph lowering. Full coverage needs recursive
  trace/hypbox validation with proof construction, followed by ordered
  literal substitution and clause-disjunction reconstruction for the three
  updates. The inherited Level 4 cutoff exclusion remains in force.

The installation theorem requires a receipt from the exact Level 4 VERIFY,
membership of the fidelity formula in the prior theorems, the pinned
definitions and wrapper gates. It preserves the full admitted theory.
Successful graph checking implies baseline derivability at the unchanged
ordered roots. This result concerns the native installation within the
existing contextual model. General evaluator correspondence and a Level 6
replay are outside its scope.

## Reproduce and measure

Use the pinned Lean toolchain, the generated ACL2 tree, and the local
#6137 and #6258 audit outputs. Earlier manifests can be supplied with
`--manifest` and `--level3-manifest`. The opt-in command starts from the
seed and checks the full ordered history and all switches and controls.

```sh
lake --no-cache build --wfail SilmarilMilawa milawa-admission
python3 -I tools/milawa/check_level5.py "$milawa" "$audit4" "$audit5"
python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
  --level4-audit "$audit4" --level5-audit "$audit5" --fourth-switch
```

The measured tail reused the 57 exact structural joins from #6375.
It regenerated the candidate start from the same ordered raw headers and
linked it at 8,095 using equality of the ordered arities, axioms, theorems,
definitions and both model flags. It rechecked 8,096–8,097 under Level 4
and tested structural equality again. The same live history then checked
8,098, the omission and before control, switch 8,099, and the after control.
The linked run took 61.96 seconds and peaked at 720,468 KiB RSS with a
120-second wall limit and 12 GiB address-space limit. The final tail from
8,098 through the paired controls took 69 ms. The public Lean command
checked the staged inputs and reached event 523 in a 45-second startup
smoke. Full sequential replay remains a separate reproduction route.
[Prior range protocol and cost](milawa-lean-level5-fidelity.md#checks-and-profiles)

The source differential compares all 25 dispatcher positions, the fallback
and all 46 wrapper formulas. It exercises 215 positive and destructive
Lean/source comparisons and three source-positive clause-update exclusion
cases. Additional checks mutate all 30 DEFINE entries, the wrapper arity,
the fidelity header and path, and the emitted baseline witness. The
four Lean theorem audits report only `propext`, `Classical.choice` and
`Quot.sound`.

[lean]: https://github.com/hiloopai/silmaril-lean/blob/79de29846c49f087755ec9ade72ecddc752044eb/docs/projects/milawa-lean-level5-fidelity.md
[reference]: https://github.com/hiloopai/silmaril-lean/blob/9f5b7fa734930740b46aaa019005708bbdf8888b/docs/projects/milawa-level5-switch.md
[repairs]: https://github.com/hiloopai/silmaril-lean/blob/f883fd8e16b011524e6e91ab3aee3a1c7a7d15f6/docs/projects/milawa-level4-switch.md
[level5]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level5.lisp
[lambda]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/lambda.lisp
