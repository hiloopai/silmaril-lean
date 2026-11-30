# Checking Milawa’s first reconstructed switch

This opt-in integration combines [native Level 2][level2] and [sequential
admission][history]. The first-switch contract and source manifest come from
[#5772 at `150ddd04`][reference]. Native Level 2 is pinned at `0660cf32`.
The admission pin started at `fc182423` and was synchronized to `7cab2e4e`,
which adds reporting and independently checked predecessor replay results.
The command starts from the pinned
`milawa2.lsp` seed with an empty theorem list and checks the original records
in order. [Source and manifest pins](../../tools/milawa/sources.json)

## Authorization and native execution

Before SWITCH, the existing sequential admission checker checks VERIFY,
DEFINE and SKOLEM with all 12 enabled Level 1 rules, including induction.
Both VERIFY phases use the Level 2-capable codec, so the active checker
determines the verdict on the control. The first-switch reader also compares
the raw announced VERIFY formula to the original second field of its appeal. The staging layer preserves each
command’s bytes and proof path. Each proof file has its own reader-label
scope.

The integration keeps two receipts. The DEFINE receipt retains the original
command and a successful predecessor admission. It pins the name, ordered
formals, raw wrapper body, NIL measure, T inlining hint, original proof path
and empty termination-proof list. In the reconstruction, STEP-OKP and FLAG
are declared at 4,572 and 4,577, and the wrapper DEFINE is 4,579. The
fidelity receipt records successful predecessor
VERIFY of the exact generated `Staged.fidelity "LEVEL2.PROOFP"` formula. The
event label serves reporting. At SWITCH the verifier checks arity four, the
live definition key of the pinned wrapper, both receipts, and exact formula
membership in the live theorem table. `switch_authorized` proves those
requirements and proves that the transition preserves the full admitted
state. The executable obtains that state by checking the prefix in memory.

The only installed implementation is `Level2.checked`. Its proof-producing
path checks the expanded witness against the fixed Level 1 checker with
the same context and flags. `active_derivable` proves baseline
derivability under either active mode. The successor admits VERIFY in this
profile. The direct Level 2 dispatcher remains available for conformance
checks. [Native rule and proof contracts](milawa-native-level2.md)

## Body correspondence and logical validity

`wrapper_value` evaluates the body of the checked DEFINE at four arguments
and obtains the exact call
`LEVEL2.FLAG-PROOFP(PROOF, X, AXIOMS, THMS, ATBL)`, under any supplied
interpretation. `realized_wrapper` transports that equality to the call of
the admitted name when the interpretation realizes the DEFINE. At the same
arguments, `candidate_agreement_of_flag` gives correspondence with
`Level2.checked` given correspondence between the delegated FLAG execution
and direct acceptance, and witness production for that direct acceptance.
The reconstructed driver also compares the admitted FLAG and STEP-OKP raw
bodies and arities. `flag_proof_body_value` and `flag_list_body_value`
reduce one evaluation step of the translated FLAG body, with the recursive
calls left in the supplied interpretation. The complete recursive evaluator
bridge, the behavior of the invoked source recognizers, and general total
witness production remain proof obligations.
[Source wrapper and recursive flag body][wrapper]

`fidelity_valid` proves validity of an exact successful predecessor VERIFY
in a model of its prior context and compatible base and ordinal operations.
A semantic interpretation of the entire source history additionally
requires validity of the initial theory and realization of the admitted
definitions and Skolem witnesses. The native switch uses the independently
proved baseline derivability guarantee of the witness path. A complete
semantic interpretation of the reconstructed source world remains open.
[Conditional admission theorem](../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Thms.lean)

## Run the checked integration

Use the original reconstructed tree as input. The Python wrapper verifies
the simplified source, the manifest, all staged indexes and proof files,
and both joined stream digests. It stages the two pinned successor-control
records, whose bytes match #5772. No state file is part of the input.

```sh
lake --no-cache build --wfail SilmarilMilawa milawa-admission
lake env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/FirstSwitch.lean
python3 -I tools/milawa/replay.py --reconstructed /path/to/books/projects/milawa --first-switch
```

The last command checks events 1–4,610 once. It checks the exact fidelity
VERIFY and switches at 4,611 and 4,612. It also tries the same SWITCH from
the unextended predecessor, and submits the pinned `BUILD.COMMUTE-OR`
control separately to predecessor and successor. A proof or admission
failure reports the first blocked event and, when available, its command
and proof hashes. On success it writes the unchanged admitted theory in
the predecessor’s receipt format for hashing. The receipt is output only. Reconstructed SBCL replay establishes the reference
verdicts. The Lean run establishes its own coverage from its checked state.

The end-to-end Lean run checked all 4,612 original records from the source
seed. It recorded the pinned wrapper at event 4,579, rejected the
fidelity-omission switch and the predecessor control, accepted the original
fidelity VERIFY at 4,611 and the SWITCH at 4,612, and accepted the same
control with a checked Level 1 witness. The successor retained 437 arities,
477 axioms and 4,185 distinct theorems.

That run used the executable at `061745657`. The subsequent predecessor
sync adds diagnostics and output-only receipt serialization after the
same first-switch checks. The synced build, local controls and 350-event
reconstructed fingerprint regression also passed.

The local regression uses an authored prefix with the same wrapper and
control. In that fixture, an admitted definition of `LOGIC.APPEALP` makes
the first fidelity disjunct derivable by Level 1. The fixture exercises the
authorization sequence, omitted fidelity, the altered wrapper, mismatched
proof conclusion, wrong candidate, label-only evidence, and the
predecessor/successor control. It supplies no history state to the
reconstructed run.

[level2]: https://github.com/hiloopai/silmaril-lean/pull/5838
[history]: https://github.com/hiloopai/silmaril-lean/commit/7cab2e4e5871935d6520f0df8ec375fbb3657d03
[reference]: https://github.com/hiloopai/silmaril-lean/blob/150ddd042934663a7f4b5ef5f190686e10545e13/docs/projects/milawa-first-switch.md
[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level2.lisp#L103-L127
