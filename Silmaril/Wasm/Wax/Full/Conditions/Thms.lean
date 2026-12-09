module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Wasm.Wax.Full.Conditions.Bounded
public import Silmaril.Wasm.Wax.Full.FrontEnd.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Conditions
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Outcomes
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Complete
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Partial
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Bridge
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Resolve
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Compose
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.ComposeFields
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.ComposeStmts
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.ComposeAttrs
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.PlanKey
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Profiles
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Idem
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Closure

public section

/-! # Configurations: the regions decide every atom

The checked part of the configuration model (`Conditions.Defs`). Every value of a string
or version variable lies in one of the variable's regions, and that region compares with
each constant of the variable exactly as the value does. So each atom of a condition
(`x = "s"`, `x != "s"`, `v op (a, b, c)`) has one value per region, and enumerating the
regions misses no assignment of values. This holds for the integer triples `-D` can give
and for every other value.

What is not proved here, and rests on the definitions of upstream's theories and on the
differential tests, is the converse direction: upstream also explores every
combination of regions, including gaps with no integer inside (its `Leq` theory is
dense). -/

namespace Silmaril.Wasm.Wax.Full.Conditions

/-- Every version value has a region comparing with every constant as it does. -/
theorem version_region_complete (cs : List (Int × Int × Int)) (v : Int × Int × Int) :
    ∃ r ∈ versionRegions cs, ∀ c ∈ cs, compareVersion v c = compareRegion r c :=
  Proofs.Wasm.Wax.Full.Conditions.version_region_complete cs v

/-- Every string value has a region equal to each constant exactly when it is. -/
theorem string_region_complete (cs : List (List UInt8)) (s : List UInt8) :
    ∃ r ∈ stringRegions cs, ∀ c ∈ cs, (r == some c) = (s == c) :=
  Proofs.Wasm.Wax.Full.Conditions.string_region_complete cs s

/-! # Configurations: equal guard outcomes, equal specialization

`configurations` keeps one region combination per distinct vector of guard outcomes over
`collect m` (`Pipeline.openConds m` is `collect m` by definition). This is justified
here, against the production traversal (`mapModuleM` is total, so `collect` and `apply`
are the functions the pipeline runs):

* `collect_eq_occModule`: `collect m` is `occModule m`, a total specification listing
  each visited condition in source order. That is the occurrence domain: field-level
  conditionals at any depth, statement-level `#[if]` guards in every instruction position
  `mapModuleM` visits, and attribute guards (except a module annotation's, which the
  grammar cannot express: see `occModule`).
* `mapModule_congr`, `apply_congr`, `apply_eq_of_outcomes`: two rewritings that agree on
  every occurrence give the same module, so two configurations with equal outcome
  vectors over `collect m` give the same `apply`d module, and so the same result in any
  pure consumer (`Preprocess.specialize`, the lowering, …) applied to it.
* `configurations_ok`: a successful exploration enumerated every combination numbered
  below `combinations vs`, and keeps exactly one representative of each outcome vector
  that occurs among them (the first, by construction). `apply_representative` combines
  the two.
* `configurations_budget`, `configurations_cap`: the two resource exits are honest. The
  budget exit fires exactly when there are more combinations than the budget; the cap
  exit only after `cap + 1` combinations with pairwise distinct outcome vectors.

Not claimed here: that the representative count equals upstream's run count, or that
the exits are where upstream truncates. Completeness for whole conditions is below. -/

/-- `collect` lists exactly the conditions `occModule` specifies, in that order. -/
theorem collect_eq_occModule (m : Module Loc) : collect m = occModule m :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.collect_eq_occModule m

/-- Two condition rewritings agreeing on every occurrence rewrite a module identically. -/
theorem mapModule_congr (g₁ g₂ : Cond → Cond) (m : Module Loc)
    (h : ∀ c ∈ collect m, g₁ c = g₂ c) : mapModule g₁ m = mapModule g₂ m :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.mapModule_congr g₁ g₂ m h

/-- Configurations agreeing on every occurrence apply to the same module. -/
theorem apply_congr (vs : Vars) (ρ ρ' : Config) (m : Module Loc)
    (h : ∀ c ∈ collect m, eval vs ρ c = eval vs ρ' c) : apply vs ρ m = apply vs ρ' m :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.apply_congr vs ρ ρ' m h

/-- **Outcome deduplication**: equal outcome vectors over `collect m` give the same
applied module. -/
theorem apply_eq_of_outcomes (vs : Vars) (ρ ρ' : Config) (m : Module Loc)
    (h : outcomes vs (collect m) ρ = outcomes vs (collect m) ρ') :
    apply vs ρ m = apply vs ρ' m :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.apply_eq_of_outcomes vs ρ ρ' m h

/-- Representative replacement for any pure consumer of the applied module. -/
theorem consumer_eq_of_outcomes {α : Type} (F : Module Loc → α) (vs : Vars) (ρ ρ' : Config)
    (m : Module Loc) (h : outcomes vs (collect m) ρ = outcomes vs (collect m) ρ') :
    F (apply vs ρ m) = F (apply vs ρ' m) :=
  congrArg F (apply_eq_of_outcomes vs ρ ρ' m h)

/-- A successful exploration: within budget, every enumerated combination has a kept
representative with its outcomes, every kept configuration is an enumerated combination,
the kept outcome vectors are pairwise distinct, and at most `cap` are kept. -/
theorem configurations_ok (vs : Vars) (conds : List Cond) (cap budget : Nat) (cs : List Config)
    (h : configurations vs conds cap budget = .ok cs) :
    combinations vs ≤ budget ∧
    (∀ k < combinations vs, ∃ ρ ∈ cs, outcomes vs conds ρ = outcomes vs conds (decode vs k)) ∧
    (∀ ρ ∈ cs, ∃ k < combinations vs, ρ = decode vs k) ∧
    (cs.map (outcomes vs conds)).Nodup ∧ cs.length ≤ cap :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.configurations_ok vs conds cap budget cs h

/-- The budget exit fires exactly past the budget, with the combination count. -/
theorem configurations_budget (vs : Vars) (conds : List Cond) (cap budget n : Nat)
    (h : configurations vs conds cap budget = .error (.budget n)) :
    n = combinations vs ∧ budget < n :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.configurations_budget vs conds cap budget n h

/-- The cap exit fires only with `cap + 1` enumerated combinations of pairwise distinct
outcome vectors in hand. -/
theorem configurations_cap (vs : Vars) (conds : List Cond) (cap budget n : Nat)
    (h : configurations vs conds cap budget = .error (.cap n)) :
    combinations vs ≤ budget ∧ n = cap + 1 ∧
    ∃ l : List Config, l.length = n ∧ (∀ ρ ∈ l, ∃ k < combinations vs, ρ = decode vs k) ∧
      (l.map (outcomes vs conds)).Nodup :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.configurations_cap vs conds cap budget n h

/-- Over a module's own occurrences, each enumerated combination applies to the same
module as one kept representative. -/
theorem apply_representative (vs : Vars) (m : Module Loc) (cap budget : Nat) (cs : List Config)
    (h : configurations vs (collect m) cap budget = .ok cs) (k : Nat) (hk : k < combinations vs) :
    ∃ ρ ∈ cs, apply vs (decode vs k) m = apply vs ρ m :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.apply_representative vs m cap budget cs h k hk

/-! # Whole conditions: every full assignment is a kept configuration

The atom-level completeness above lifts to whole conditions, against `Preprocess`'s
evaluator (the one `-D` uses), with `eval` structurally total:

* `wellFormed_of_scan`: the conditions `Pipeline` scans (`conds.foldlM scan []`) are
  `WellFormed` against the variables it collects.
* `eval_complete`: for a `-D` assignment giving each variable of `vs` a value of its kind
  (`Assigns`), some numbered combination makes the evaluator fold every well-formed
  condition, without a diagnostic, to that combination's `eval`.
* `configurations_complete`: with a successful exploration, that combination can be a
  kept representative, for all the scanned conditions at once.
* `eval_congr`: `eval` reads only the regions of the condition's variables (the
  interface a sound partial evaluation, such as a pruned search's, is stated against).

Not covered: partial assignments (`-D` leaving some variable unset), which leave
residual conditions; and the converse, that every combination is realized by values
(false for a version gap with no integer triple, which upstream's dense `Leq` theory
still explores). -/

/-- The conditions `Pipeline` scans are well-formed against the variables it collects. -/
theorem wellFormed_of_scan {conds : List Cond} {vs : Vars} (h : conds.foldlM scan [] = .ok vs) :
    ∀ c ∈ conds, WellFormed vs c :=
  Proofs.Wasm.Wax.Full.Conditions.Complete.wellFormed_of_scan h

/-- Every full assignment agrees, on every well-formed condition, with a numbered
combination: the `-D` evaluator folds the condition to its `eval`, without diagnostic. -/
theorem eval_complete {vs : Vars} {env : List (String × CondValue)} (hA : Assigns vs env) :
    ∃ k < combinations vs, ∀ c, WellFormed vs c →
      evalCond env c = .ok (.ofBool (eval vs (decode vs k) c)) :=
  Proofs.Wasm.Wax.Full.Conditions.Complete.eval_complete hA

/-- **Completeness of a successful exploration**: every full assignment of the scanned
variables agrees with one kept configuration on all the scanned conditions. -/
theorem configurations_complete {conds : List Cond} {vs : Vars} {cap budget : Nat}
    {cs : List Config} {env : List (String × CondValue)}
    (hscan : conds.foldlM scan [] = .ok vs) (hA : Assigns vs env)
    (hconf : configurations vs conds cap budget = .ok cs) :
    ∃ ρ ∈ cs, ∀ c ∈ conds, evalCond env c = .ok (.ofBool (eval vs ρ c)) :=
  Proofs.Wasm.Wax.Full.Conditions.Complete.configurations_complete_evalCond hscan hA hconf

/-- `eval` reads only the regions of the condition's variables. -/
theorem eval_congr (vs : Vars) (ρ ρ' : Config) (c : Cond)
    (h : ∀ x ∈ condVars c, ρ.lookup x = ρ'.lookup x) : eval vs ρ c = eval vs ρ' c :=
  Proofs.Wasm.Wax.Full.Conditions.Complete.eval_congr vs ρ ρ' c h

/-! # Partial evaluation (`Conditions.Bounded`)

`evalPartial ρ c` is the value `ρ` fixes for `c`, or `.unknown`; the pruned search
represents a subtree by it.

* `evalPartial_sound`: a known value is `eval`'s value in every lookup-preserving extension
  of `ρ` (`Config.Extends`). No hypothesis on the variables or the condition is needed:
  `evalPartial` answers only from a binding of the kind the atom reads (`.bool` for a
  variable, `.version` for a version comparison, `.string` for `=`/`!=` with a string),
  or from literals, and otherwise says `.unknown`; an extension keeps those bindings.
  `fixedOutcomes_sound` lifts this to an outcome vector.
* `evalPartial_complete` and `fixedOutcomes_decode`: on a numbered combination, which
  binds every scanned variable to a region of its kind, `evalPartial` is known on every
  well-formed condition, equal to `eval`; so every scanned outcome is fixed. This is
  where the scanned-variable hypotheses (`WellFormed`, from `scan`) are used: a variable
  bound at another kind, or a comparison `scan` rejects (an ordered string comparison,
  an ordered comparison of sub-conditions), would be `.unknown` or differ.

These are ingredients for the pruned search's exactness, not that exactness: nothing
here is about `prunedConfigurations` itself, its budget, or its order, and nothing is
about upstream's runs or truncation. -/

/-- A known partial value holds in every lookup-preserving extension. -/
theorem evalPartial_sound (vs : Vars) {ρ ρ' : Config} (hx : ρ.Extends ρ') {c : Cond} {b : Bool}
    (h : evalPartial ρ c = .known b) : eval vs ρ' c = b :=
  Proofs.Wasm.Wax.Full.Conditions.PartialEval.sound vs hx c b h

/-- Fixed outcomes hold in every lookup-preserving extension. -/
theorem fixedOutcomes_sound (vs : Vars) {ρ ρ' : Config} (hx : ρ.Extends ρ') (conds : List Cond)
    (v : List Bool) (h : fixedOutcomes conds ρ = some v) : outcomes vs conds ρ' = v :=
  Proofs.Wasm.Wax.Full.Conditions.PartialEval.fixedOutcomes_sound vs hx conds v h

/-- On a numbered combination, `evalPartial` is known on every well-formed condition. -/
theorem evalPartial_complete (vs : Vars) (k : Nat) {c : Cond} (hc : WellFormed vs c) :
    evalPartial (decode vs k) c = .known (eval vs (decode vs k) c) :=
  Proofs.Wasm.Wax.Full.Conditions.PartialEval.complete_decode vs k hc

/-- On a numbered combination, every scanned condition's outcome is fixed. -/
theorem fixedOutcomes_decode {conds : List Cond} {vs : Vars}
    (hscan : conds.foldlM scan [] = .ok vs) (k : Nat) :
    fixedOutcomes conds (decode vs k) = some (outcomes vs conds (decode vs k)) :=
  Proofs.Wasm.Wax.Full.Conditions.PartialEval.fixedOutcomes_decode hscan k

/-! # The bridge: `apply` then specialization is `-D`'s specialization

These are equalities of the module each path produces at its specialization stage, the
input to the next stage; not equivalence of the command line. `-D` (`wax-full-lean`
decodes each `-D` into `Options.defines`, and `frontEnd` parses, then calls
`specialize o.defines`) produces `specialize env m`. For each kept configuration `ρ`,
`Pipeline.checkConfigurations` lowers `specialize [("<configuration>", .bool true)]
(apply vars ρ m)`. For a full assignment `env` of the scanned variables (`Assigns`), the
two are equal whenever `ρ` agrees with `env` on every collected condition, and a
successful exploration keeps such a `ρ` (`frontEnd_representative` restates this at the
`frontEnd` call itself).

The domain is `occUnwalkedModule m = []`: no condition where `collect` and
specialization walk differently. Outside it the two ASTs differ
(`Conditions.Bridge.Tests` pins one fixture of each kind, with the compilers' observed
verdicts); this is not about which inputs compile.

Also excluded: an empty `env` (`specialize []` is the identity, `-D` given nothing), and
partial assignments. Nothing here is about the lowering beyond its two inputs being
equal (the two paths then use different lowering entry points), about the stitched
output, or about upstream's own runs. -/

/-- `-D` specialization commutes with a rewriting the evaluator cannot tell apart on any
collected condition, where the two walks agree. -/
theorem specialize_mapModule (env env' : List (String × CondValue)) (g : Cond → Cond)
    (m : Module Loc) (henv : env ≠ []) (henv' : env' ≠ []) (hu : occUnwalkedModule m = [])
    (h : ∀ c ∈ collect m, specEval env c = specEval env' (g c)) :
    specialize env m = specialize env' (mapModule g m) :=
  Proofs.Wasm.Wax.Full.Conditions.Bridge.specialize_mapModule env env' g m henv henv' hu h

/-- **The bridge**: a configuration agreeing with a full `-D` assignment on every
collected condition specializes, after `apply`, to the module `-D` gives. -/
theorem specialize_apply {m : Module Loc} {vs : Vars} {env : List (String × CondValue)}
    {ρ : Config} (hscan : (collect m).foldlM scan [] = .ok vs) (hA : Assigns vs env)
    (henv : env ≠ []) (hu : occUnwalkedModule m = [])
    (hρ : ∀ c ∈ collect m, evalCond env c = .ok (.ofBool (eval vs ρ c))) :
    specialize env m = specialize [("<configuration>", .bool true)] (apply vs ρ m) :=
  Proofs.Wasm.Wax.Full.Conditions.Bridge.specialize_apply hscan hA henv hu hρ

/-- After a successful exploration, some kept configuration gives, through `apply` and
specialization, exactly the module a full `-D` assignment gives. -/
theorem specialize_representative {m : Module Loc} {vs : Vars} {cap budget : Nat}
    {cs : List Config} {env : List (String × CondValue)}
    (hscan : (collect m).foldlM scan [] = .ok vs) (hA : Assigns vs env) (henv : env ≠ [])
    (hu : occUnwalkedModule m = []) (hconf : configurations vs (collect m) cap budget = .ok cs) :
    ∃ ρ ∈ cs, specialize env m = specialize [("<configuration>", .bool true)] (apply vs ρ m) :=
  Proofs.Wasm.Wax.Full.Conditions.Bridge.specialize_representative hscan hA henv hu hconf

/-- The bridge at the front end's own call: for source bytes that parse, `frontEnd` under
full `-D` bindings gives the module a kept configuration gives through `apply` and
specialization. -/
theorem frontEnd_representative {o : Options} {b : ByteArray} {m : Module Loc} {vs : Vars}
    {cap budget : Nat} {cs : List Config} (hparse : parseBytes b = .ok m)
    (hscan : (collect m).foldlM scan [] = .ok vs) (hA : Assigns vs o.defines)
    (henv : o.defines ≠ []) (hu : occUnwalkedModule m = [])
    (hconf : configurations vs (collect m) cap budget = .ok cs) :
    ∃ ρ ∈ cs, frontEnd o b =
      (specialize [("<configuration>", .bool true)] (apply vs ρ m)).mapError .specialize := by
  obtain ⟨ρ, hρ, h⟩ := specialize_representative hscan hA henv hu hconf
  exact ⟨ρ, hρ, by rw [← h]; simp only [frontEnd, hparse]; rfl⟩

/-! # A full assignment resolves every condition

Under a full `-D` assignment of the scanned variables, specialization leaves no open
condition, where it walks every collected one (`occUnwalkedModule m = []`): every
conditional field, statement `#[if]` and attribute guard folds to a constant and is spliced
or dropped. So the front end hands the lowering a module without conditionals
(`DashD.Thms`). Outside that domain a condition specialization does not walk stays, and
`collect` still finds it. -/

/-- Specialization under a full assignment of the scanned variables leaves no open
condition. -/
theorem specialize_full_resolves {m m' : Module Loc} {vs : Vars} {env : List (String × CondValue)}
    (hscan : (collect m).foldlM scan [] = .ok vs) (hA : Assigns vs env) (henv : env ≠ [])
    (hu : occUnwalkedModule m = []) (hs : specialize env m = .ok m') : collect m' = [] :=
  Proofs.Wasm.Wax.Full.Conditions.Resolve.specialize_full_resolves env hscan hA henv hu hs

/-! # Partial `-D`: evaluations compose

Under partial `-D` bindings the evaluator (`Preprocess.evalCond`, the one specialization
uses) leaves a condition residual when a variable it needs is unbound. Splitting the
bindings composes: evaluating under `e₁ ++ e₂` is evaluating under `e₁`, then, if a
condition `c'` is left, evaluating `c'` under `e₂`. Hypotheses, each with a witness
against it in `Conditions.Defines.Tests` (directly on `evalCond`, and at module level):

* `e₂` binds no variable `e₁` binds. With an overlap the later binding wins in the
  combined `-D`, but the first pass has already decided the condition.
* Every binding of a scanned variable has its kind. Otherwise a diagnostic depends on
  evaluation order: `any(a, t = "x")` with `t` bound to a boolean fails in a first pass
  binding only `t`, while the combined pass with `a` true short-circuits and succeeds.
* The condition is `WellFormed` (`scan` establishes it, `wellFormed_of_scan`).

An empty `e₁` or `e₂` is allowed. This is about conditions; the module-level law for
`specialize` is checked on fixtures (`Conditions.Defines.Tests`), not proved here. -/

/-- **Partial evaluations compose**: under disjoint, well-kinded bindings, `-D` with
`e₁ ++ e₂` evaluates a well-formed condition as `e₁` then, on what is left, `e₂`; no
diagnostic arises. -/
theorem evalCond_compose {vs : Vars} {e₁ e₂ : List (String × CondValue)}
    (hdis : ∀ x, lookupDefine e₁ x ≠ none → lookupDefine e₂ x = none)
    (hk : ∀ x i v, vs.lookup x = some i → lookupDefine (e₁ ++ e₂) x = some v → kindOf v = i.kind)
    {c : Cond} (hc : WellFormed vs c) :
    ∃ r₁, evalCond e₁ c = .ok r₁ ∧
      evalCond (e₁ ++ e₂) c = (match r₁ with | .residual c' => evalCond e₂ c' | r => .ok r) :=
  Proofs.Wasm.Wax.Full.Conditions.Compose.evalCond_compose hdis hk hc

/-! # Partial `-D` on modules: two specializations are one (field-level guards)

On modules whose only conditions are guards of conditional fields (`FieldGuards`: every
other field holds no condition, no module annotation is guarded, each guard is
`WellFormed`), and under the bindings of `evalCond_compose` (disjoint, of the scanned
variables' kinds), all three specializations succeed, and `specialize e₂` of
`specialize e₁ m` is `specialize (e₁ ++ e₂) m`, at exact `Module Loc` equality. Both sides
are built by the production walk: a selected branch is spliced in, its conditional wrapper
dropped, in the same way on both sides; a conditional still residual after both steps keeps
its field location and its branches' locations. A branch selected in either step, and an
empty `e₁` or `e₂`, are covered. `exModule_compose` instantiates the law on a concrete
nested module with source locations (`exModule_fieldGuards`).

Not covered here: statement-level `#[if]` and guarded attributes (`Conditions.Defines.Tests`
checks the law on fixtures with them, and finds no counterexample), and idempotence of
`specialize e` (the composition law does not give it: `e` repeated is not disjoint from
itself). -/

/-- **Two specializations are one** on modules with field-level guards only. -/
theorem specialize_compose_fields {vs : Vars} {e₁ e₂ : List (String × CondValue)}
    (hdis : ∀ x, lookupDefine e₁ x ≠ none → lookupDefine e₂ x = none)
    (hk : ∀ x i v, vs.lookup x = some i → lookupDefine (e₁ ++ e₂) x = some v → kindOf v = i.kind)
    {m : Module Loc} (h : FieldGuards vs m) :
    ∃ m₁, specialize e₁ m = .ok m₁ ∧ specialize e₂ m₁ = specialize (e₁ ++ e₂) m :=
  Proofs.Wasm.Wax.Full.Conditions.ComposeFields.specialize_compose_fields hdis hk h

/-- The same law with every step's success visible (no paired failures). -/
theorem specialize_compose_fields_ok {vs : Vars} {e₁ e₂ : List (String × CondValue)}
    (hdis : ∀ x, lookupDefine e₁ x ≠ none → lookupDefine e₂ x = none)
    (hk : ∀ x i v, vs.lookup x = some i → lookupDefine (e₁ ++ e₂) x = some v → kindOf v = i.kind)
    {m : Module Loc} (h : FieldGuards vs m) :
    ∃ m₁ m', specialize e₁ m = .ok m₁ ∧ specialize e₂ m₁ = .ok m' ∧
      specialize (e₁ ++ e₂) m = .ok m' :=
  Proofs.Wasm.Wax.Full.Conditions.ComposeFields.specialize_compose_fields_ok hdis hk h

/-- A concrete, nested member of the domain: `#[if(a)] { #[if(b)] { fn f() {} } #[else]
{ fn g() {} } }`, with source locations. -/
theorem exModule_fieldGuards :
    FieldGuards exVars exModule :=
  Proofs.Wasm.Wax.Full.Conditions.ComposeFields.exModule_fieldGuards

/-- The law on that module: `b := false`, then `a := true`. -/
theorem exModule_compose :
    ∃ m₁ m', specialize [("b", .bool false)] exModule =
        .ok m₁ ∧ specialize [("a", .bool true)] m₁ = .ok m' ∧
      specialize ([("b", .bool false)] ++ [("a", .bool true)]) exModule = .ok m' :=
  Proofs.Wasm.Wax.Full.Conditions.ComposeFields.exModule_compose

/-! # Two specializations are one, with statement-level guards

The same law on `StmtGuards`: conditional fields, plus statement-level `#[if]` in function
bodies and global initializers, every guard `WellFormed`, no guarded attribute.

Statement and operand positions are walked differently, and need separate premises:
`specInstrs` walks a statement list and splices the statements of a selected `#[if]`
branch into it (several siblings in place of one), while `specOne` walks an operand
position, where an `#[if]` is an internal error. `OkStmt`/`OkOperand` say every `#[if]`
sits in a statement position, by the positions `specDesc` walks (a block used as an
operand, such as `do { #[if(a)] { … } 1; }`, holds a statement list). In the examples checked
(`h(#[if(a)] {…})`, `1 + #[if…]`, `let x = #[if…]`), the parser rejects an `#[if]` in an
operand position; that is an observation, not proved for all parsed input, so
`OkStmt`/`OkOperand` stay hypotheses.

As for fields, both sides are built by the production walk: a selected branch's
statements are spliced in, the `#[if]` wrapper dropped, in the same way on both sides;
an `#[if]` still residual after both steps keeps its location and its bodies'.
`exStmtModule_compose` instantiates the law on a concrete function with nested statement
guards and source locations. Guarded attributes and idempotence are not covered. -/

/-- **Two specializations are one** with statement-level guards: every step succeeds,
and the two-step result is the one-step result, at exact `Module Loc` equality. -/
theorem specialize_compose_stmts_ok {vs : Vars} {e₁ e₂ : List (String × CondValue)}
    (hdis : ∀ x, lookupDefine e₁ x ≠ none → lookupDefine e₂ x = none)
    (hk : ∀ x i v, vs.lookup x = some i → lookupDefine (e₁ ++ e₂) x = some v → kindOf v = i.kind)
    {m : Module Loc} (h : StmtGuards vs m) :
    ∃ m₁ m', specialize e₁ m = .ok m₁ ∧ specialize e₂ m₁ = .ok m' ∧
      specialize (e₁ ++ e₂) m = .ok m' :=
  Proofs.Wasm.Wax.Full.Conditions.ComposeStmts.specialize_compose_stmts_ok hdis hk h

/-- The field-guard profile is a special case of the statement-guard profile. -/
theorem fieldGuards_stmtGuards {vs : Vars} {m : Module Loc} (h : FieldGuards vs m) :
    StmtGuards vs m :=
  Proofs.Wasm.Wax.Full.Conditions.ComposeStmts.fieldGuards_stmtGuards h

/-- A concrete member of the domain: `fn k() { #[if(a)] { #[if(b)] { nop; } #[else]
{ unreachable; } } }`, with source locations. -/
theorem exStmtModule_guards : StmtGuards exVars exStmtModule :=
  Proofs.Wasm.Wax.Full.Conditions.ComposeStmts.exStmtModule_guards

/-- The law on that module: `b := false`, then `a := true`. -/
theorem exStmtModule_compose :
    ∃ m₁ m', specialize [("b", .bool false)] exStmtModule = .ok m₁ ∧
      specialize [("a", .bool true)] m₁ = .ok m' ∧
      specialize ([("b", .bool false)] ++ [("a", .bool true)]) exStmtModule = .ok m' :=
  Proofs.Wasm.Wax.Full.Conditions.ComposeStmts.exStmtModule_compose

/-! # Two specializations are one, with guarded attributes

`Preprocess.specAttrs` evaluates an attribute's guard and keeps the attribute without its
guard (true), drops it (false), or keeps it with the residual guard at the guard's
location (undecided); the attribute's name, value and span are kept as they are
(`specAttrs_guard`). The value is not walked.

`AttrGuards` is a module profile allowing such guards: each field other than a
conditional meets `FieldWalkOk`, by `specField`'s equations: well-formed guards where the walk
evaluates one (statement guards in function bodies and global initializers, in statement
positions; the guards of the attributes of functions, globals, tags, memories, tables,
imports and module annotations). Data and element segments (offsets, initializers and
attributes alike), type definitions and aliases, memory data, table initializers and
attribute values are outside the walk: both passes return them as they are, so the law
holds there with no premise, and says nothing about what they mean. The hypotheses on the
bindings are those of `evalCond_compose`; a binding of the wrong kind under a
short-circuit in an attribute guard is a counterexample (`Conditions.Defines.Tests`).
The profiles nest (`stmtGuards_attrGuards`, below). Idempotence is not covered. -/

/-- One guarded attribute: kept without its guard, dropped, or kept with the residual
guard, its name, value and span unchanged. -/
theorem specAttrs_guard (e : List (String × CondValue)) (a : Attribute) (g : Located Cond)
    (rest : List Attribute) (hg : a.guard = some g) {r : CondResult}
    (hr : specEval e g.desc = pure r) :
    specAttrs e (a :: rest) = (do
      let rest' ← specAttrs e rest
      pure ((match r with
        | .true_ => [{ a with guard := none }]
        | .false_ => []
        | .residual c => [{ a with guard := some ⟨c, g.loc⟩ }]) ++ rest')) :=
  Proofs.Wasm.Wax.Full.Conditions.ComposeAttrs.specAttrs_guard e a g rest hg hr

/-- **The attribute-list law**: under the bindings of `evalCond_compose`, with every guard
of the list well-formed, both passes and the combined pass of `specAttrs` succeed, and the
second pass of the first's result is the combined result. -/
theorem specAttrs_compose {vs : Vars} {e₁ e₂ : List (String × CondValue)}
    (hdis : ∀ x, lookupDefine e₁ x ≠ none → lookupDefine e₂ x = none)
    (hk : ∀ x i v, vs.lookup x = some i → lookupDefine (e₁ ++ e₂) x = some v → kindOf v = i.kind)
    {as : List Attribute} (h : GuardsWF vs as) :
    ∃ as₁ as', specAttrs e₁ as = pure as₁ ∧ specAttrs e₂ as₁ = pure as' ∧
      specAttrs (e₁ ++ e₂) as = pure as' := by
  obtain ⟨r, h1, h2, r', h3⟩ := Proofs.Wasm.Wax.Full.Conditions.ComposeAttrs.attrs_compose hdis hk as h
  exact ⟨r, r', h1, h2.trans h3, h3⟩

/-- **Two specializations are one** with guarded attributes: every step succeeds, and the
two-step result is the one-step result, at exact `Module Loc` equality. -/
theorem specialize_compose_attrs_ok {vs : Vars} {e₁ e₂ : List (String × CondValue)}
    (hdis : ∀ x, lookupDefine e₁ x ≠ none → lookupDefine e₂ x = none)
    (hk : ∀ x i v, vs.lookup x = some i → lookupDefine (e₁ ++ e₂) x = some v → kindOf v = i.kind)
    {m : Module Loc} (h : AttrGuards vs m) :
    ∃ m₁ m', specialize e₁ m = .ok m₁ ∧ specialize e₂ m₁ = .ok m' ∧
      specialize (e₁ ++ e₂) m = .ok m' :=
  Proofs.Wasm.Wax.Full.Conditions.ComposeAttrs.specialize_compose_attrs_ok hdis hk h

/-- A concrete member of the domain, with guarded `export` attributes on a function (whose
body holds a statement guard) and a global, and source locations. -/
theorem exAttrModule_guards : AttrGuards exVars exAttrModule :=
  Proofs.Wasm.Wax.Full.Conditions.ComposeAttrs.exAttrModule_guards

/-- The law on that module: `b := false`, then `a := true`. -/
theorem exAttrModule_compose :
    ∃ m₁ m', specialize [("b", .bool false)] exAttrModule = .ok m₁ ∧
      specialize [("a", .bool true)] m₁ = .ok m' ∧
      specialize ([("b", .bool false)] ++ [("a", .bool true)]) exAttrModule = .ok m' :=
  Proofs.Wasm.Wax.Full.Conditions.ComposeAttrs.exAttrModule_compose
/-! # The owner plan's seed key

`plan` (Phase A) skips a queued seed when an earlier run's seed had the same key
(`seedKey`: which retained configurations satisfy every literal of the seed; `plan`'s
local `key` is `seedKey vs configs`). If two seeds with equal keys are tested under the
same appended literals, they yield the same satisfiability result: `satisfiable` of
`s ++ l` reads `s` only through its key entries. That is a local property of the plan's
satisfiability test; it does not say what the skipped run would have done otherwise
(its decisions, owners or queue), nor anything about the plan as a whole. It is about
the retained configurations (the ones `configurations` keeps, which `plan` is given),
not about upstream's seed deduplication by BDD identity. -/

/-- **Equal seed keys, equal satisfiability under every suffix.** -/
theorem satisfiable_append_of_seedKey {vs : Vars} {configs : List Config} {s₁ s₂ : Literals}
    (h : seedKey vs configs s₁ = seedKey vs configs s₂) (l : Literals) :
    satisfiable vs configs (s₁ ++ l) = satisfiable vs configs (s₂ ++ l) :=
  Proofs.Wasm.Wax.Full.Conditions.PlanKey.satisfiable_append_of_seedKey h l

/-- Equal seed keys stay equal under every suffix. -/
theorem seedKey_append_of_seedKey {vs : Vars} {configs : List Config} {s₁ s₂ : Literals}
    (h : seedKey vs configs s₁ = seedKey vs configs s₂) (l : Literals) :
    seedKey vs configs (s₁ ++ l) = seedKey vs configs (s₂ ++ l) :=
  Proofs.Wasm.Wax.Full.Conditions.PlanKey.seedKey_append_of_seedKey h l

/-- Example: two different seeds, `a` and `not(not(a))`, with the same key... -/
theorem exSeeds_ne : exSeed₁ ≠ exSeed₂ := Proofs.Wasm.Wax.Full.Conditions.PlanKey.exSeeds_ne

theorem exSeeds_key : seedKey exVars exConfigs exSeed₁ = seedKey exVars exConfigs exSeed₂ :=
  Proofs.Wasm.Wax.Full.Conditions.PlanKey.exSeeds_key

/-- ...a suffix, `b`, that cuts the configurations the seed holds from two to one... -/
theorem exSuffix_cuts :
    seedKey exVars exConfigs exSeed₁ = [true, true, false, false] ∧
      seedKey exVars exConfigs (exSeed₁ ++ exSuffix) = [true, false, false, false] :=
  Proofs.Wasm.Wax.Full.Conditions.PlanKey.exSuffix_cuts

/-- ...and a suffix, `not(a)`, under which both seeds are unsatisfiable. -/
theorem exSuffix_unsat :
    satisfiable exVars exConfigs (exSeed₁ ++ exSuffixFalse) = false ∧
      satisfiable exVars exConfigs (exSeed₂ ++ exSuffixFalse) = false :=
  Proofs.Wasm.Wax.Full.Conditions.PlanKey.exSuffix_unsat

/-! # The staged-specialization profiles nest

`FieldGuards ⊆ StmtGuards ⊆ AttrGuards`, strictly at the last step, so the composition laws
`specialize_compose_fields_ok`, `specialize_compose_stmts_ok` and
`specialize_compose_attrs_ok` are stated on nested domains. The inclusions only relate the
premises: a non-conditional field with both `occField f = []` and `occUnwalkedField f = []`
meets `FieldWalkOk` (no `#[if]` in it, by `ok_of_occ_nil`, and no guard to check). The second
equation is not redundant: `occField` does not record a module annotation's attribute
guards, and `occUnwalkedField` does. Positions outside the walk stay outside it. -/

/-- An instruction holding no condition has no `#[if]`, so it meets both premises. -/
theorem ok_of_occ_nil (y : Instr Loc) (h : occInstr y = []) : OkStmt y ∧ OkOperand y :=
  Proofs.Wasm.Wax.Full.Conditions.Profiles.ok_of_occ_nil y h

/-- `StmtGuards` is included in `AttrGuards`. -/
theorem stmtGuards_attrGuards {vs : Vars} {m : Module Loc} (h : StmtGuards vs m) :
    AttrGuards vs m :=
  Proofs.Wasm.Wax.Full.Conditions.Profiles.stmtGuards_attrGuards h

/-- `FieldGuards` is included in `AttrGuards`. -/
theorem fieldGuards_attrGuards {vs : Vars} {m : Module Loc} (h : FieldGuards vs m) :
    AttrGuards vs m :=
  Proofs.Wasm.Wax.Full.Conditions.Profiles.fieldGuards_attrGuards h

/-- The last inclusion is strict: `exAttrModule`'s guarded `export` attributes keep it out
of `StmtGuards`. -/
theorem exAttrModule_not_stmtGuards : ¬ StmtGuards exVars exAttrModule :=
  Proofs.Wasm.Wax.Full.Conditions.Profiles.exAttrModule_not_stmtGuards

/-- An inhabited instance through the inclusion. -/
theorem exStmtModule_attrGuards : AttrGuards exVars exStmtModule :=
  Proofs.Wasm.Wax.Full.Conditions.Profiles.exStmtModule_attrGuards

/-! # Specialization under the same bindings is idempotent

Under bindings `e` whose present bindings agree with the scanned kinds (every binding of a
scanned variable has that variable's kind; variables may be unbound), the evaluator
answers a well-formed condition without diagnostic, and when the answer is `.residual c'`,
evaluating `c'` under the same `e` answers `.residual c'` (`evalCond_idem`). So
`specialize e` of a `FieldGuards` module succeeds and specializing its result again under
`e` gives it back, at exact `Module Loc` equality (`specialize_idem_fields`). An empty `e`
is the identity (`specialize []` does not walk). This is not the composition law: `e`
repeated is not disjoint from itself.

The premises are sufficient, not shown necessary. On a finite set of probes,
`Conditions.Defines.Tests` observes idempotence where a binding of the wrong kind is
short-circuited, or a residual is not well-formed; those probes found no counterexample
where the first pass succeeds, which is not a proof for all such inputs. With
statement-level guards, see `specialize_idem_stmts`; with guarded attributes,
`specialize_idem_attrs`. -/

/-- **Residual guards are fixed points** under the same well-kinded bindings. -/
theorem evalCond_idem {vs : Vars} {e : List (String × CondValue)}
    (hk : ∀ x i v, vs.lookup x = some i → lookupDefine e x = some v → kindOf v = i.kind)
    {c : Cond} (hc : WellFormed vs c) :
    ∃ r, evalCond e c = .ok r ∧ ∀ c', r = .residual c' → evalCond e c' = .ok (.residual c') :=
  Proofs.Wasm.Wax.Full.Conditions.Idem.evalCond_idem hk hc

/-- **Idempotence** of `specialize e` on field-level guards: it succeeds, and specializing
its result again under the same `e` gives it back. -/
theorem specialize_idem_fields {vs : Vars} {e : List (String × CondValue)}
    (hk : ∀ x i v, vs.lookup x = some i → lookupDefine e x = some v → kindOf v = i.kind)
    {m : Module Loc} (h : FieldGuards vs m) :
    ∃ m₁, specialize e m = .ok m₁ ∧ specialize e m₁ = .ok m₁ :=
  Proofs.Wasm.Wax.Full.Conditions.Idem.specialize_idem_fields hk h

/-- **Idempotence** of `specialize e` with statement-level guards (`StmtGuards`): it succeeds,
and specializing its result again under the same `e` gives it back, at exact `Module Loc`
equality. It is the instance `e₁ = e₂ = E = e` of the traversal used for composition
(`ComposeStmts.fields_compose_stmt_gen`), with the evaluator's fixed point
(`evalCond_idem`) for each guard. -/
theorem specialize_idem_stmts {vs : Vars} {e : List (String × CondValue)}
    (hk : ∀ x i v, vs.lookup x = some i → lookupDefine e x = some v → kindOf v = i.kind)
    {m : Module Loc} (h : StmtGuards vs m) :
    ∃ m₁, specialize e m = .ok m₁ ∧ specialize e m₁ = .ok m₁ :=
  Proofs.Wasm.Wax.Full.Conditions.Idem.specialize_idem_stmts hk h

/-- **Idempotence** of `specialize e` on `AttrGuards` modules: it succeeds, and specializing
its result again under the same `e` gives it back, at exact `Module Loc` equality. It is
the instance `e₁ = e₂ = E = e` of the traversal used for composition
(`ComposeAttrs.fields_compose_attrs_gen`). As for `specialize_compose_attrs_ok`, the
domain asks well-formed guards only where `specField` evaluates one; data and element
segments, memory data, table initializers and attribute values are returned as they are
by both passes, and nothing is claimed about their meaning. -/
theorem specialize_idem_attrs {vs : Vars} {e : List (String × CondValue)}
    (hk : ∀ x i v, vs.lookup x = some i → lookupDefine e x = some v → kindOf v = i.kind)
    {m : Module Loc} (h : AttrGuards vs m) :
    ∃ m₁, specialize e m = .ok m₁ ∧ specialize e m₁ = .ok m₁ :=
  Proofs.Wasm.Wax.Full.Conditions.Idem.specialize_idem_attrs hk h

/-! # Specialization maps `AttrGuards` into itself

Under the same well-kinded bindings as idempotence, a residual guard is well-formed
against the same `vs` (`residual_wf`: an atom stays residual as itself, `all`/`any` keep
residual members, `not` and `=`/`!=` rebuild from residual operands, which are
non-literal). The walk keeps every `#[if]` in a statement position: a decided statement
`#[if]` splices a statement list into a statement list, and a residual one keeps its
specialized branches; operand positions keep their constructors. A decided conditional
field splices a branch that is itself in `AttrGuards`, and a residual one keeps the
residual guard and its specialized branches. Attribute guards are dropped, removed with
their attribute, or replaced by their residual. Positions outside the walk (data and
element segments, memory data, table initializers, attribute values) are left unchanged
and outside the theorem's guard requirements. Nothing is claimed without `hk`, nor for `StmtGuards` or
`FieldGuards` closure. -/

/-- **A residual guard is well-formed**: under well-kinded bindings, a well-formed guard
evaluates without diagnostic, and a residual answer is well-formed and non-literal. -/
theorem evalCond_residual_wf {vs : Vars} {e : List (String × CondValue)}
    (hk : ∀ x i v, vs.lookup x = some i → lookupDefine e x = some v → kindOf v = i.kind)
    {c : Cond} (hc : WellFormed vs c) :
    ∃ r, evalCond e c = .ok r ∧ ∀ c', r = .residual c' → WellFormed vs c' ∧ isLiteral c' = false :=
  Proofs.Wasm.Wax.Full.Conditions.Closure.evalCond_residual_wf hk hc

/-- **Closure** of `AttrGuards` under `specialize e`: it succeeds, and its result is again
in `AttrGuards` for the same `vs`. -/
theorem specialize_attrGuards {vs : Vars} {e : List (String × CondValue)}
    (hk : ∀ x i v, vs.lookup x = some i → lookupDefine e x = some v → kindOf v = i.kind)
    {m : Module Loc} (h : AttrGuards vs m) :
    ∃ m₁, specialize e m = .ok m₁ ∧ AttrGuards vs m₁ :=
  Proofs.Wasm.Wax.Full.Conditions.Closure.specialize_attrGuards hk h

/-- A checked instance: `b := true` on `exAttrModule` (in `AttrGuards exVars`,
`exAttrModule_guards`) splices `f`'s decided `#[if(b)]` branch, keeps `f`'s `export` with the
residual guard `a`, and drops `g`'s `export`, giving exactly `exAttrSpecialized`. -/
theorem exAttrModule_specialized :
    specialize [("b", .bool true)] exAttrModule = .ok exAttrSpecialized :=
  Proofs.Wasm.Wax.Full.Conditions.Closure.exAttrModule_specialized

/-- `specialize_attrGuards` on that instance: the output is in `AttrGuards exVars`. -/
theorem exAttrSpecialized_attrGuards : AttrGuards exVars exAttrSpecialized :=
  Proofs.Wasm.Wax.Full.Conditions.Closure.exAttrSpecialized_attrGuards

end Silmaril.Wasm.Wax.Full.Conditions
