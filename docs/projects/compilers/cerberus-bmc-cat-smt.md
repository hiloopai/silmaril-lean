# Finite Cerberus CAT checks as SMT assertions

[`CatSmt.compileScript`](../../../Silmaril/Cerberus/Bmc/CatSmt/Defs.lean) takes a finite [CAT AST](cerberus-bmc-cat.md), SMT terms for the raw input cells, and declarations. It emits a `Logic.Smt.Script` with one Boolean assertion per ordinary CAT check, in source order. It does not emit SMT-LIB text or invoke a solver.

The compiler uses the same dependency-order name resolution and endpoint preparation as the CAT evaluator. Raw sets do not implicitly test activity. Raw relational composition tests the pivot's activity; binding and check boundaries mask endpoints. Outer `+`, outer `*`, and acyclicity use the finite Warshall encoding from [#7796](https://github.com/hiloopai/silmaril-lean/pull/7796), with the same pivot order as CAT. `*` adds identity only on active vertices. Unresolved names (including self and forward references), duplicate bindings, and invalid use of the reserved HB binding are rejected as in the evaluator. The script inlines relation and closure terms; the expanded AST can grow exponentially. No stage sharing is implemented.

The [public theorems](../../../Silmaril/Cerberus/Bmc/CatSmt/Thms.lean) compare terms to `Cat.Env`. `eval_compileChecks` preserves the ordered results and binding/name errors. `script_holds_iff` compares a model's assertion satisfaction to `Program.evalChecks` when the input terms interpret that environment. `script_sat_iff` is restricted to compatible environment/model pairs, assuming every declaration-sort-respecting model interprets the input terms. Arbitrary `Cat.Env` values need not be representable by a given input-term choice, and compatible environments need not come from bounded C execution witnesses. The latter correspondence, UB and report extraction, Preexec, and upstream solver correspondence are outside this seam.

[`Program.run_checks`](../../../Silmaril/Cerberus/Bmc/Cat/Thms.lean) also projects a successful report's labelled checks to `Program.evalChecks`; diagnostic failures need not yield a report.

The [regression](../../../Silmaril/Cerberus/Bmc/CatSmt/Tests.lean) compiles all five ordinary checks from the pinned RC11 AST. Its only declared symbol is a Boolean reverse RF cell, so every well-sorted model decodes to one of two finite candidates. The generated script is satisfiable; appending an assertion of that same RF cell makes it unsatisfiable, since enabling it makes `coh` and `sb_rf` fail. This fixture checks the encoding, not C execution feasibility.

```sh
lake build --wfail +Silmaril.Cerberus.Bmc.CatSmt.Tests \
  +Silmaril.Cerberus.Bmc.CatSmt.Audits +tests.cerberus.BmcCat \
  +Silmaril.Cerberus.Bmc.GuardedSmt.Audits
```
