# Experimental BLC halting bridges

The leaf Lake target `BLCTuringExperiment` checks both directions in
`tests/calculi/blc_turing`. The forward theorem `exists_normalization_tm2`
uses the BLC certificate search to produce one code for Mathlib's TM2 machine
`PartrecToTM2.tr`. The code fixes the start label and its finite,
transition-closed support `codeSupp c Cont'.halt` for every input. Execution
halts exactly when `WordHalts` holds, including the requirements of exact
decoding and closedness. The input is the singleton list containing Mathlib's
encoding of the word. The check also proves computability of the actual TM2
main stack as a list of symbol codes.
[BLC certificate search](https://github.com/hiloopai/silmaril-lean/pull/6008) ·
[Mathlib TM2 simulation and support](https://github.com/leanprover/downstream-lean4/blob/569134c2fc750d92baa85d50cd925a7e20a93dd2/mathlib4/Mathlib/Computability/TuringMachine/ToPartrec.lean)

For each pair of positive state and symbol counts, `compileTable_computable`
gives a computable map from the parent's finite tables to complete closed BLC
words. The proof represents the tape by two finite lists and checks that each
bounded run agrees with the parent's state and relative tape. Minimization
over those runs recovers `Machine.haltTime`. Applying the exact BLC compiler
gives `compileTable_exact` for blank-tape halting and `WordHalts`.
The equivalences concern termination. The reverse proof recovers the parent's
first-halt count in the intermediate partial function, and the BLC observation
records only whether normalization occurs.
[Exact BLC compiler](https://github.com/hiloopai/silmaril-lean/pull/6001)

```sh
lake build --wfail BLCTuringExperiment
```
