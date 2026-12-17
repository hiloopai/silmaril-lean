# Read-only framing in partial derivations

**Neel Krishnaswami** resolves question Q from decision 72 of *ssa-v2*
by changing the rule in decision 74. His standard sequentially consistent
(SC) soundness theorem on runs then needs just one conditional law.
If the rules allow `fixUnif` at either flag, the pool equality must satisfy
full equational uniformity. Disabling that rule alone suffices. The same
choice works for the release/acquire (RA) soundness theorem.

## Which rule and which theorem?

Import [`Silmaril.SSA.KrishnaswamiPartialRo.Thms`][api]. Names below are
relative to `SSA.V60339516`. The [preceding version][step2] remains in
`SSA.Vff77e904`, which owns the shared judgements, laws and effect algebra.

Given a partial region typing at `L, P, ε` and `𝓔.pred .ro ε`, the
[rule][rules] conjoins `F'` with the entry and exit assertions, adds a
separate frame `F`, then appends effect `δ`. It requires
`F'.LocksetFree`. The conclusion is partial and the region term is
unchanged. The preceding rule also allowed total typings, with the
lockset condition needed only at partial mode. Where both rules are
enabled, `strengthenToPartial` in the [client][client] uses
`forgetReg` followed by `roInv` on a total input. It gives precisely the
partial conclusion described in the [decision table](decisions-60339516.md).

| Source in `lean/SSA/` | Theorem or constructor | What to check |
| --- | --- | --- |
| `Generic/Calculus/Conc/{Rules,MetaRules}` | `Ref.{CDer,CDerOn,CStep}.roInv` | Ordinary derivations, derivations with a rule mask, and individual steps all use the same partial rule. |
| `Generic/Calculus/Conc/Meta{Frame,Rewrite,SimAt,Subst,Then}` | `Ref.CDerOn.{frameOK,simOK,simAtOK,substOK,thenOK}` | The inductions rebuild the partial step. In substitution the lockset-free assertion is pulled back along the substitution. The individual rule-closure hypotheses still apply. |
| `SC/Conc/{Sound,SoundEqRuns,SoundOrder}` | `Ref.CDerOn.{soundIn_seg,soundIn_runsSeg,effR}` | Segment hypotheses still quantify over both modes, and the enabled `acquire1` guard remains. The separate direct effect proof excludes `roInv`. |
| `SC/Conc/SoundRunsOrder` | [`Ref.CDerOn.{soundIn,sound,sem_pool}`][order] | An abstract safety relation needs read-only framing only at `.part`. On SC runs the proof supplies it. `sem_pool` still checks the machine, specifications, effects, laws, determinacy and full uniformity where applicable. |
| `SC/{Conc,Std}/EqPoolHolesRuns`, `SC/Std/{SoundRunsOrder,SoundRunsOrderLaws,DetOrder,DetConv}` | `Ref.CDerOn.ctxEq`, [`SC.Std.{CDerOn,CEq}.sound_std`][std] | Standard laws and determinacy are discharged. The region equation works at either flag and gives contextual equality including deadlock. |
| `SC/Std/{ClosedBelow,EffOrderForkRuns}` | `SC.Std.CDerOn.run_tripleTotal_below_std`, `SC.Std.effR_forkJoin_of_der_runs` | The first transfers a separately derived total typing along an equation. The second compares the effect of fork followed by join with that of sequential execution. |
| `RA/{SafetyRunsErase,AdequacyRuns}` | `Ref.CDerOn.sound_ra`, [`RAV.run_triple_std`, `RAV.run_tripleTotal_std`][ra] | The partial RA witness suffices for the induction. The triples still require the initial precondition, and the total triple needs a total typing with the observation framed on exit. |

Krishnaswami's two [later corollaries][cor] give
`SC.Std.CDerOn.reg_std hU h` (run validity and the declared effect)
and `SC.Std.CEq.ctxEq_std hU h` (contextual equality). The names
ending in `_noRo` retain the author's unused exclusion of `roInv`.

## Version boundary

Silmaril's [compatibility proofs][compat] embed each revised derivation
into the previous system. The converse is proved when
`¬ R false .roInv`, the flag of a typing. The new rule does not justify
the previous total framing premise, change the semantics of total
typing, or prove [full uniformity][unif]. The [common-token obstruction][token]
concerns choosing a total witness. At `60339516` and `65c6efbd`,
equation-to-effect transfer takes an equation at flag `false`. The
author's later change to accept either flag is outside this version.

## Sources and checks

See the [author notice][notice], `notes/concurrent/invariant-safety.md`
§7.12 and `notes/concurrent/theorems.md` §6.3. The
[21-file inventory][inv] records SHA-256 hashes for decision 74
(`ddf4dcc1116f105276491c273e51aef94a960449`), unchanged at
`60339516e2b6f1faa0aac140207081adfca4c53e`. The [two additions][later]
are from `65c6efbd780080efc293bff9c46334581a70db0b`. Total closures at
the former pin are outside this import.

Comparing the same 21 modules with
`ff77e9047eafd3ef8dc127ac841d28152639861d` on Lean 4.34.0 gives
[47 changed types and 20 changed values at unchanged types][changes].
The index uses names relative to `SSA.V60339516` and modules relative
to `Silmaril.SSA.KrishnaswamiPartialRo`. These are direct changes in
the elaborated expressions. More declarations depend on the new rules.

In a comparison with the author's Lean 4.34.0 build, the public kernel
accepted 643 constants at the transported source types. This includes
571 names from the 21 files, 70 from supporting modules and the two
later corollaries. Constructors and generated recursors count as names.
The comparison adjusts namespaces, the finite-set union instance and
definitionally equal standard-model projections.

Of 184 constants with values, 176 match after expanding generated helpers
and applying the [Step2 comparison][compare] to the new namespace.
The other eight are the following.

* Four induction scripts (`frameOK`, `simAtOK`, `stoupOK`, `substOK`)
  agree after adjusting name qualifications and making one
  `MSubst.liftC_val` rewrite explicit. Their elaborated proofs differ.
* `CStep.safeIn` and `prog3_eq_noRo` use the preceding proofs via the
  rule inclusions.
* Lean generates `StoupRules.casesOn` and `StoupRules.recOn`.

The [audit][audit] checks all 48 proof forwarders, the three constructor
tables, the public exports, unique ownership and the transitive axioms.

Silmaril specializes the preceding constructor types, uses the author's
revised inductions, and supplies the module split, rule inclusions,
[client][client] and [audit][audit]. The client applies `roInv` to
`exit7` from an inhabited initial token. It checks SC and RA soundness,
a contextual equation, and the change of mode at the last rule.
The absence of a total `roInv` step alone says nothing about deriving
the same judgement by a different rule.

```sh
m=Silmaril.SSA.KrishnaswamiPartialRo.Thms
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/partial-ro/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/partial-ro/Audit.lean
lake env leanchecker --fresh "$m"
make check CHECK_TARGETS="+$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[step2]: ../krishnaswami-step2.md
[api]: ../../../../Silmaril/SSA/KrishnaswamiPartialRo/Thms.lean
[rules]: ../../../../Silmaril/SSA/KrishnaswamiPartialRo/Conc/Rules/Defs.lean
[order]: ../../../../Silmaril/SSA/KrishnaswamiPartialRo/Conc/SoundRunsOrder/Thms.lean
[std]: ../../../../Silmaril/SSA/KrishnaswamiPartialRo/Std/DetConv/Thms.lean
[cor]: ../../../../Silmaril/SSA/KrishnaswamiPartialRo/Std/Corollaries/Thms.lean
[ra]: ../../../../Silmaril/SSA/KrishnaswamiPartialRo/RA/AdequacyRuns/Thms.lean
[compat]: ../../../../Silmaril/SSA/KrishnaswamiPartialRo/Conc/SafetySound/Thms.lean
[unif]: krishnaswami-fix-unif-runs.md
[token]: same-token-union.md
[inv]: ../../../../tests/ssa/partial-ro/60339516.tsv
[changes]: ../../../../tests/ssa/partial-ro/changes.tsv
[later]: ../../../../tests/ssa/partial-ro/65c6efbd.tsv
[client]: ../../../../tests/ssa/partial-ro/Client.lean
[compare]: ../../../../tests/ssa/krishnaswami/Step2Audit.lean
[audit]: ../../../../tests/ssa/partial-ro/Audit.lean
