# Sequential calculi and translations

**Neel Krishnaswami**, *ssa-v2*, `80df7eaef18731316a51ccf036a32b6eb662b033`.
**N** denotes `notes/lambda-iter-and-eec.md` and **P** denotes `notes/proofs.md`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[sequential checklist](../sequential.md#calculi). Krishnaswami authored the
calculi, translations and original proofs. The [port](../../../../../Silmaril/SSA/Krishnaswami/)
exports `lean/SSA/X/Y.lean` as `Silmaril.SSA.Krishnaswami.X.Y.Thms`
in namespace `SSA`. The [new results](#additional-proofs-and-limits)
are separate. No port rules are changed.

## Calculi

The equation generators below are constructors of inductive derivability
relations. Their semantic validity is a theorem. Each relation has reflexivity,
symmetry, transitivity and congruence for the corresponding term formers.

| Source | Judgment or rule | Public evidence and qualifications |
|---|---|---|
| N §§1.1–1.2, P §0.1 | Two effects, data variables and instructions | [Iter.Syntax](../../../../../Silmaril/SSA/Krishnaswami/Iter/Syntax/Defs.lean). `Var.z/s` use typed de Bruijn indices. In `Tm`, `pop` preserves the input effect. `eop` and `iter` require `.imp`. Common-effect premises use `Tm.up` for subsumption. |
| N §1.3, P §0.2 | Sequencing | [Eqv](../../../../../Silmaril/SSA/Krishnaswami/Iter/Eqv/Thms.lean) is at `.imp`. `let_eta`, `let_beta` (pure input), `let_assoc`. The `_bind` rules cover `pop`, `eop`, `pair` (left first), `inl`, `inr`, `letpair`, `case`, `abort`, `iter`. |
| Same, P §2.1 | Data equations and conversions | `unit_eta` requires purity. `pair_beta/eta`, `case_beta_l/r`, `case_eta`, `let_case`, `init`. Krishnaswami adds `let_pair_assoc` with the tail weakened past both components. [Iter.Derived](../../../../../Silmaril/SSA/Krishnaswami/Iter/Derived/Thms.lean) proves substitution congruence, strong `letpair_eta_pure`, `case_eta_pure`, `zero_eta_self`, `zero_eta_pure`, and `let_abort` even for impure input. Independence of the added rule is unresolved. |
| N §1.3 | Feedback | `iter_beta` unfolds, `let_iter` postcomposes at the left exit, `codiag` flattens two right feedback tags. The nested body is weakened from the inner state context. `unif` requires a pure change of state and the commuting body equation. |
| N §§2–3.1, 6 | EEC† typing | [EEC.Syntax](../../../../../Silmaril/SSA/Krishnaswami/EEC/Syntax/Defs.lean). `Val` has no stoup. `Cmp` has zero or one. `llam` binds its own, `thunk` takes an empty one. `U P = I ⊸ P`, `F A = F A ⊗ I`. Data excludes **all** linear function types (N §2.1 qualifies §6). Returners admit iteration, label types admit fix. |
| N §2.4, P §0.3 | EEC† equations and instructions | [VEq/CEq](../../../../../Silmaril/SSA/Krishnaswami/EEC/Eqv/Thms.lean) give linear and ordinary application, unit and tensor βη, additive product and coproduct βη, top and empty uniqueness, data βη and both let β rules. `force_thunk` and `thunk_force` are derived. `iter_beta/nat/codiag/unif` mirror `fix_beta/nat/diag/unif`. [interpC](../../../../../Silmaril/SSA/Krishnaswami/EEC/Sem/Thms.lean) uses independent `eopD` for `opd` and `eopL` with a continuation for `opl`. Purity excludes both, loops and `lapp` (including force), recursively inside values. |
| N §§3.2, 6, P §§0.2, 2.2 | Labels, regions and recursion | [Lab.Syntax](../../../../../Silmaril/SSA/Krishnaswami/Lab/Syntax/Defs.lean) uses pure data and one label stoup. `slet` replaces the whole record. [VEqv/LEqv](../../../../../Silmaril/SSA/Krishnaswami/Lab/Eqv/Thms.lean) retain data β and strong η, arrow βη, projections, record η, top uniqueness, both lets and four fix rules. `fix_unif` requires the square and `LTm.Pure` (no `op` or `fix`). A recursive group binds its record separately in the blocks and in the calling region. |
| P §§0.4, 2.1–2.2 | Substitution and record representation | `Iter.Derived`, [Lab.Derived](../../../../../Silmaril/SSA/Krishnaswami/Lab/Derived/Thms.lean) lift renamings and simultaneous pure substitutions under binders. `LEqv.ssubst` respects equations on both sides. [Trans.Dispatch](../../../../../Silmaril/SSA/Krishnaswami/Trans/Dispatch/Thms.lean) proves syntax commutation, purity and congruence, `dispatch_tab`, `tab_dispatch`, `unpack_pack`, `pack_unpack`, including empty records. |
| N §1.4, P §§3.1–3.4 | Indexed interpretation | Over a cartesian distributive base with `IndexedElgotFreyd`, `Interp.interpP` is a base map. `interp` sequences with bind and iter. `interpL` returns a stoup tag, taking an extra argument for a label. `Iter.SemSubst` and `Lab.SemSubst` give reindexing, `interp_up`, and `interpL_ssubst` by reversed sequencing. [sound](../../../../../Silmaril/SSA/Krishnaswami/Iter/Sound/Thms.lean), [sound_val, interpL_pure, sound_lab](../../../../../Silmaril/SSA/Krishnaswami/Lab/Sound/Thms.lean) need no commutativity. See [Categories](../sequential.md#categories) for strength and [Completeness](../sequential.md#completeness) for the model class. |

## Translations

| Source | What is preserved | Public evidence and qualifications |
|---|---|---|
| N §§3.1, 4.2–4.3, P §§4.1–4.3 | Typing | [Trans.Embed](../../../../../Silmaril/SSA/Krishnaswami/Trans/Embed/Defs.lean) sends values by `Tm.toVal` and terms by `Tm.E` to empty-stoup returns. The iteration body splits its data tag into a computation sum. [Trans.Defs](../../../../../Silmaril/SSA/Krishnaswami/Trans/Defs/Thms.lean) gives `C = Cren id`. Cases bind a join. Iter binds exit and feedback. `LTm.D` returns the erased stoup, extending the context by the erased result only for labels. Projections inject tags, records branch, top aborts. `Trans.DSubst` proves literal substitution and `LTm.Pure.D` produces a pure witness with literal subsumption. |
| P §§6.1–6.4 | Continuation and substitution | [CLemmas](../../../../../Silmaril/SSA/Krishnaswami/Trans/CLemmas/Thms.lean) gives congruence, literal `Cren_ssubst` with weakening, and `Cren_case` by equation. [CSubst](../../../../../Silmaril/SSA/Krishnaswami/Trans/CSubst/Thms.lean) gives `C_pure` by substitution and `C_subst` with lifted simultaneous substitution, both by `LEqv`. [DEqv](../../../../../Silmaril/SSA/Krishnaswami/Trans/DEqv/Thms.lean) gives `Eqv.D_ssubst_reg/lbl`. The body runs first, then the replacement label, weakened under the extra argument in the label case. |
| N §4.4, P §§5, 6.5–6.9 | Both round trips | `Tm.C_eqv`, `Eqv.of_LEqv`, `Eqv.D_C`, `RoundTrip.C_D` retain the continuation as a let or a tabulated stoup substitution. `Tm.Cren_inl_jump/inr_jump` eliminate tail tags. [Equivalence](../../../../../Silmaril/SSA/Krishnaswami/Trans/Equivalence/Thms.lean) uses the identity jump or decoding. [Denot](../../../../../Silmaril/SSA/Krishnaswami/Trans/Denot/Thms.lean) identifies D with interpretation and C with bind. Dispatch selects the appropriate exit for general records. |
| N §4.1, P §§7.1–7.4 | EEC† duality | [Dual](../../../../../Silmaril/SSA/Krishnaswami/EEC/Dual/Part1/Thms.lean) fixes data, reverses linear arrows and stoup direction, exchanges answer/unit, tensor/arrow, product/sum, top/empty, instructions and iter/fix. `VTy.dv_dv`, `CTy.dc_dc`, `Ctx.dv_dv`, `RTy.dl_toC`, `LTy.dr_toC` supply transports. [DualSubst](../../../../../Silmaril/SSA/Krishnaswami/EEC/DualSubst/Thms.lean) gives literal value substitution and reversed `CEq.dc_ssubst` for any side condition. |
| P §§0.4, 7.2, 7.5 | Two distinct hypotheses | [Derived](../../../../../Silmaril/SSA/Krishnaswami/EEC/Derived/Thms.lean) proves the seven commuting conversions for tensor, match, absurd, let, pair, case and abort. Renaming and simultaneous equation substitution use `Side.Stable` under **renaming**. [DualEqv](../../../../../Silmaril/SSA/Krishnaswami/EEC/DualEqv/Thms.lean) uses `U.Dual U'` to send admitted returner maps to reversed label maps and conversely. `pure_stable` and `pure_dual` discharge these for syntactic purity. `Side.none` disables both uniformity rules. Semantic soundness uses [validates_pure](../../../../../Silmaril/SSA/Krishnaswami/EEC/Purity/Thms.lean). |
| P §§7.6–7.7 | Reflection and CPS | [DualInvol](../../../../../Silmaril/SSA/Krishnaswami/EEC/DualInvol/Thms.lean) proves `VEq.dv_dv`, `CEq.dc_dc_stoup`, `dc_dc_empty` (unit elimination), `dc_dc_star` (plug unit). Reflection uses the reverse side implication. [Tm.C_eq_E_dc](../../../../../Silmaril/SSA/Krishnaswami/Trans/CPS/Thms.lean) compares CPS with dualized E after casts and plugging the abstracted continuation, for any side condition. `LEqv.toCEq_pure` embeds label equations. |

## Additional proofs and limits

Import [Silmaril.SSA.CalculiTranslations.Thms](../../../../../Silmaril/SSA/CalculiTranslations/Thms.lean).
Names below are in `SSA.CalculiTranslations`.

| Source | New proof or correction |
|---|---|
| P §§0.1, 4 | [Purity](../../../../../Silmaril/SSA/CalculiTranslations/Purity.lean). `effectFree_iff` characterizes retyping by literal subsumption. `embedding_purity` preserves and reflects that test. `isData_iff` characterizes the image of the first-order grammar. |
| P §§0.3, 7 | [Bridge](../../../../../Silmaril/SSA/CalculiTranslations/Bridge.lean). Literal involution on terms with a stoup is false. `double_dual_not_literal` moves a projection inside a let but preserves the equation (§7.6). `substitution_breaks_purity` in Purity substitutes an η-expanded linear map into a pure let. The result fails the test yet remains equal to the stoup. Equation substitution survives. |
| N §§3.1, 4.1 | `embedding_return` reduces E of a pure term to its returned value. `embedding_congr` sends λ_iter equations to EEC†. Both sides of `embedding_iff_cps` are EEC† equations with `Side.pure`. This does not establish conservativity of arbitrary EEC† derivations over the fragments. |
| N §§3, 6 | [Tags](../../../../../Silmaril/SSA/CalculiTranslations/Tags.lean) gives inverse linear maps between a pair of arrows and one arrow on a sum, and dually `tensor_sum`. [Loop](../../../../../Silmaril/SSA/CalculiTranslations/Loop.lean) proves `decode_loop`, `label_loop`, `factorial_body`, `factorial_cps`, `factorial_denotation`. Arithmetic symbols are uninterpreted. No numerical evaluation or termination premise is needed for translation. |
| N §4.2, P §6.1 | [Sharing](../../../../../Silmaril/SSA/CalculiTranslations/Sharing.lean) proves `Cren_affine` and `Affine.uses_le`. [Size](../../../../../Silmaril/SSA/CalculiTranslations/Size.lean) proves `Cren_size` ≤ continuation size + 15 × input size. Abort can drop the continuation. `tests_size` and `pairs_size` give linear shared and exponential inlined families with equations. Counts exclude types, index sizes and execution cost. |

## Reproduce

The [client](../../../../../tests/ssa/calculi-translations/Client.lean) combines the public
rules. The last command reuses the [SSA closure audit](../../../../../tests/ssa/heap-interference/Audit.lean)
with this topic as its root.

```sh
make check CHECK_TARGETS="+Silmaril.SSA.CalculiTranslations.Thms +Silmaril.SSA.Krishnaswami.Iter.Sound.Thms"
lake env lean -DwarningAsError=true tests/ssa/calculi-translations/Client.lean
lake env leanchecker --fresh Silmaril.SSA.CalculiTranslations.Thms
sed 's/HeapInterference/CalculiTranslations/g' tests/ssa/heap-interference/Audit.lean | lake env lean --stdin
```
