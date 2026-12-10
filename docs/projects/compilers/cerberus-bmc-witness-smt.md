# Finite Cerberus RF and coherence witness search as SMT

[`WitnessSmt.script`](../../../Silmaril/Cerberus/Bmc/WitnessSmt/Defs.lean) emits a typed Boolean/integer `Logic.Smt.Script` for a fixed finite event space. Its only variables are a total RF selector and an integer coherence clock for each event. The selectors occupy declaration indices `0 .. n-1`, and the clocks `n .. 2*n-1`. Their names are `w` followed by the decimal index; declaration names are proved distinct. The script asserts `0 ≤ selector < n` for *every* event, including inactive events and nonreads.

The caller supplies activity, event metadata (`ConcreteRC11.Event`, including thread tags and action forms), directional location and value facts, and the structural `po`, `asw`, `addr`, `data`, and `ctrl` matrices. Kinds, raw CAT sets, initial tags and internal/external thread relations come from that metadata. `loc` is the supplied directional matrix, `poLoc` is `po ∧ loc`, and `rfi`/`rfe` refine the derived raw RF by thread equality. CAT computes `id` and `rfInv`; the unused `atomicloc`, `nonatomicloc`, `scClk`, and `crit` cells default to false, as in the concrete pinned C fragment. Visibility is immaterial because the script checks only ordinary assertions.

The script translates [`BaseWitness`](cerberus-bmc-base-witness.md)'s three families: active reads select an active writer satisfying directional `sameLoc(read, source)` and the supplied value check; distinct active same-location writes have unequal clocks; every initial clock is zero and every noninitial clock is positive. Raw `rf` is oriented source-to-read and requires only a read target and a matching selector. Raw `co` is strict clock order on same-location writes. Neither raw relation is masked by activity. The [finite CAT compiler](cerberus-bmc-cat-smt.md) then emits the ordinary checks from the pinned RC11 AST.

The [public theorem](../../../Silmaril/Cerberus/Bmc/WitnessSmt/Thms.lean) `script_sat_iff` relates script satisfiability to the existence of finite RF and clock choices passing `BaseWitness.Witness.check` and all pinned ordinary CAT checks. The codec theorems prove that encoding then decoding recovers both fields, and that decoding a satisfying model preserves its values on the declared cells. There is no arbitrary interpretation premise: those cell equations imply the `CatSmt.Interprets` judgment for the generated terms.

For an arbitrary model, `Represents.unique` fixes both fields. `Represents.of_agrees` transports that evidence to any model agreeing on the witness declarations, including models extended with stage definitions or valuation tags. The two fields cover all declared cells, so `Represents.wellTyped` derives their sorts and `Represents.script_holds_iff` needs no separate sort premise. Selector range alone is insufficient. A Boolean clock can leave every selector in range while preventing representation.

The [regressions](../../../Silmaril/Cerberus/Bmc/WitnessSmt/Tests.lean) accept a two-event witness where an active read selects an initial write, and prove actual script unsatisfiability after appending an equality that forces that read to select itself (a bounded but invalid source).

This is not generation of candidate inputs, a source realization theorem, SMT-LIB serialization or external solver equivalence, report extraction, or full bounded Core. It does not check a Preexec partition or change Preexec. CAT still inlines its terms, so expanded AST size can grow exponentially. The
[Preexec adapter](cerberus-bmc-preexec-smt.md) supplies the fixed inputs from
existing guarded actions and connects decoded satisfying models to Lean extraction.

```sh
lake build --wfail +Silmaril.Cerberus.Bmc.WitnessSmt.Tests \
  +Silmaril.Cerberus.Bmc.WitnessSmt.Audits +tests.cerberus.BmcBaseWitness \
  +tests.cerberus.BmcConcreteRC11 +Silmaril.Cerberus.Bmc.CatSmt.Tests
```
