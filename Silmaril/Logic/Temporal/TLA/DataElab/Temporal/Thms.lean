module

public import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs
public import Silmaril.Logic.Temporal.TLA.Thms

namespace Silmaril.Logic.Temporal.TLA.DataElab.Temporal

public section

universe u

variable {V : Type u} {signature : ExternalSignature} {fragment : Fragment}
    (I : Interpretation V signature fragment) (ρ : RigidEnv V)
    (p : Predicate signature fragment) (obs : Observation signature fragment) (s t : State V)

theorem unchanged_iff :
    (Predicate.unchanged obs).toAction I ρ s t ↔ obs.eval I ρ t = obs.eval I ρ s :=
  I.booleans.holds_ofProp _

theorem square_iff :
    (p.bracket .square obs).toAction I ρ s t ↔ p.toAction I ρ s t ∨ obs.eval I ρ t = obs.eval I ρ s :=
  I.booleans.holds_ofProp _

theorem angle_iff :
    (p.bracket .angle obs).toAction I ρ s t ↔ p.toAction I ρ s t ∧ obs.eval I ρ t ≠ obs.eval I ρ s :=
  I.booleans.holds_ofProp _

/-- ENABLED uses an independent successor over all flexible assignments. -/
theorem enabled_iff : p.enabled.toStatePred I ρ s ↔ ∃ t, p.toAction I ρ s t :=
  I.booleans.holds_ofProp _

/-- A replayed `ENABLED` (book §17.8) is target-space enabledness of its home
operand at the substituted source: the successor ranges over every valuation,
not over images of host states. -/
theorem actionIn_enabledFrom {S : Type u} (binds : List (Resolution.BindingId × ScopedExpr signature fragment))
    (witnesses : Witnesses V) (read : S → State V) (s t : S) :
    (p.enabledFrom binds).actionIn I ρ witnesses read s t ↔
      (p.actionWith I ρ witnesses).enabled (substituteState binds I ρ witnesses (read s)) :=
  I.booleans.holds_ofProp _

theorem enabledFrom_iff (binds : List (Resolution.BindingId × ScopedExpr signature fragment)) :
    (p.enabledFrom binds).toStatePred I ρ s ↔
      ∃ u, p.toAction I ρ (substituteState binds I ρ
        (fun _ => (Operations.base (fragment := fragment) I.data).enum []) s) u :=
  I.booleans.holds_ofProp _

/-- The test of a replayed WF or SF is the replayed `ENABLED ⟨q⟩_homeObs` at the
same host state; its actual steps are those of the substituted `p` and `obs`. -/
theorem toFormulaIn_fairnessFrom {S : Type u} (kind : Surface.Fairness)
    (binds : List (Resolution.BindingId × ScopedExpr signature fragment))
    (q : Predicate signature fragment) (homeObs : Observation signature fragment)
    (witnesses : Witnesses V) (read : S → State V) :
    (Form.fairnessFrom kind p obs binds q homeObs).toFormulaIn I ρ witnesses read =
      Form.fairWhen kind (p.actionIn I ρ witnesses read) (obs.evalIn I ρ witnesses read) fun s =>
        ((q.bracket .angle homeObs).enabledFrom binds).actionIn I ρ witnesses read s s := by
  simp only [Form.toFormulaIn, actionIn_enabledFrom]
  exact congrArg _ (funext fun _ => propext (exists_congr fun _ => (I.booleans.holds_ofProp _).symm))

theorem toFormulaIn_weakFairFrom {S : Type u} (binds : List (Resolution.BindingId × ScopedExpr signature fragment))
    (q : Predicate signature fragment) (homeObs : Observation signature fragment)
    (witnesses : Witnesses V) (read : S → State V) :
    (Form.fairnessFrom .weak p obs binds q homeObs).toFormulaIn I ρ witnesses read =
      .weakFairWhen (p.actionIn I ρ witnesses read) (obs.evalIn I ρ witnesses read) fun s =>
        ((q.bracket .angle homeObs).enabledFrom binds).actionIn I ρ witnesses read s s :=
  toFormulaIn_fairnessFrom I ρ p obs .weak binds q homeObs witnesses read

theorem toFormulaIn_strongFairFrom {S : Type u} (binds : List (Resolution.BindingId × ScopedExpr signature fragment))
    (q : Predicate signature fragment) (homeObs : Observation signature fragment)
    (witnesses : Witnesses V) (read : S → State V) :
    (Form.fairnessFrom .strong p obs binds q homeObs).toFormulaIn I ρ witnesses read =
      .strongFairWhen (p.actionIn I ρ witnesses read) (obs.evalIn I ρ witnesses read) fun s =>
        ((q.bracket .angle homeObs).enabledFrom binds).actionIn I ρ witnesses read s s :=
  toFormulaIn_fairnessFrom I ρ p obs .strong binds q homeObs witnesses read

/-- When the substituted action and subscript are the home ones read through the
state map `g` of `binds`, the replayed fairness has the home action pulled back as
its steps and the home-space enabledness at `g s` as its test. This is a
hypothesis, discharged per definition: substitution is not assumed to commute
with lowering. -/
theorem toFormulaIn_fairnessFrom_of_agree {S : Type u} (kind : Surface.Fairness)
    (binds : List (Resolution.BindingId × ScopedExpr signature fragment))
    (q : Predicate signature fragment) (homeObs : Observation signature fragment)
    (witnesses : Witnesses V) (read : S → State V)
    (hp : p.actionIn I ρ witnesses read =
      (q.actionWith I ρ witnesses).comap fun s => substituteState binds I ρ witnesses (read s))
    (hobs : obs.evalIn I ρ witnesses read =
      fun s => homeObs.evalWith I ρ witnesses (substituteState binds I ρ witnesses (read s))) :
    (Form.fairnessFrom kind p obs binds q homeObs).toFormulaIn I ρ witnesses read =
      Form.fairWhen kind ((q.actionWith I ρ witnesses).comap fun s => substituteState binds I ρ witnesses (read s))
        (fun s => homeObs.evalWith I ρ witnesses (substituteState binds I ρ witnesses (read s))) fun s =>
          ((q.actionWith I ρ witnesses).angle (homeObs.evalWith I ρ witnesses)).enabled
            (substituteState binds I ρ witnesses (read s)) := by
  simp only [Form.toFormulaIn, hp, hobs]

/-- The `WF` case of `toFormulaIn_fairnessFrom_of_agree`: `Formula.weakFairFrom g`. -/
theorem toFormulaIn_weakFairFrom_of_agree {S : Type u}
    (binds : List (Resolution.BindingId × ScopedExpr signature fragment))
    (q : Predicate signature fragment) (homeObs : Observation signature fragment)
    (witnesses : Witnesses V) (read : S → State V)
    (hp : p.actionIn I ρ witnesses read =
      (q.actionWith I ρ witnesses).comap fun s => substituteState binds I ρ witnesses (read s))
    (hobs : obs.evalIn I ρ witnesses read =
      fun s => homeObs.evalWith I ρ witnesses (substituteState binds I ρ witnesses (read s))) :
    (Form.fairnessFrom .weak p obs binds q homeObs).toFormulaIn I ρ witnesses read =
      .weakFairFrom (fun s => substituteState binds I ρ witnesses (read s))
        (q.actionWith I ρ witnesses) (homeObs.evalWith I ρ witnesses) :=
  toFormulaIn_fairnessFrom_of_agree I ρ p obs .weak binds q homeObs witnesses read hp hobs

/-- The `SF` case of `toFormulaIn_fairnessFrom_of_agree`: `Formula.strongFairFrom g`. -/
theorem toFormulaIn_strongFairFrom_of_agree {S : Type u}
    (binds : List (Resolution.BindingId × ScopedExpr signature fragment))
    (q : Predicate signature fragment) (homeObs : Observation signature fragment)
    (witnesses : Witnesses V) (read : S → State V)
    (hp : p.actionIn I ρ witnesses read =
      (q.actionWith I ρ witnesses).comap fun s => substituteState binds I ρ witnesses (read s))
    (hobs : obs.evalIn I ρ witnesses read =
      fun s => homeObs.evalWith I ρ witnesses (substituteState binds I ρ witnesses (read s))) :
    (Form.fairnessFrom .strong p obs binds q homeObs).toFormulaIn I ρ witnesses read =
      .strongFairFrom (fun s => substituteState binds I ρ witnesses (read s))
        (q.actionWith I ρ witnesses) (homeObs.evalWith I ρ witnesses) :=
  toFormulaIn_fairnessFrom_of_agree I ρ p obs .strong binds q homeObs witnesses read hp hobs

/-- `p \cdot q` holds iff one intermediate valuation of every flexible
declaration ends a `p` step and starts a `q` step. -/
theorem compose_iff (q : Predicate signature fragment) :
    (p.compose q).toAction I ρ s t ↔ ∃ m, p.toAction I ρ s m ∧ q.toAction I ρ m t :=
  I.booleans.holds_ofProp _

/-- In any selected state space, including one extended by hidden coordinates,
the intermediate state ranges over that whole space rather than the image of `read`. -/
theorem actionIn_compose {S : Type u} (q : Predicate signature fragment) (witnesses : Witnesses V)
    (read : S → State V) (s t : S) :
    (p.compose q).actionIn I ρ witnesses read s t ↔
      (p.actionIn I ρ witnesses read).compose (q.actionIn I ρ witnesses read) s t :=
  I.booleans.holds_ofProp _

/-- The replay equation of `\AA` (book §§16.2.4, 17.8): satisfaction on every
extension of `σ` up to stuttering, with the binder read at its own coordinate.
Under INSTANCE replay the body's home variables read their substituted host
expressions through `read`; the binder's coordinate is apart from all of them. -/
theorem sat_flexQuant_forall {S : Type u} (binder : Resolution.BindingId) (body : Form signature fragment)
    (witnesses : Witnesses V) (read : S → State V) (σ : Behavior S) :
    ((Form.flexQuant .forall binder body).toFormulaIn I ρ witnesses read).Sat σ ↔
      ∀ τ : Behavior (S × V), StutterEquiv σ (τ.map Prod.fst) →
        (body.toFormulaIn I ρ witnesses (extendState read binder)).Sat τ :=
  Formula.sat_forallFlex _ σ

theorem CheckedFormula.sat_stutterInvariant (formula : CheckedFormula signature fragment) :
    StutterInvariant (formula.toFormula I ρ).Sat :=
  (formula.toFormula I ρ).sat_stutterInvariant

/-- A parsed `F -+-> G` is the reference equation of book §16.2.4: every prefix of
`n` states that some behavior of full valuations extends to `F` has its `n + 1`
state prefix extended to `G` by some such behavior, from the empty prefix on. -/
theorem CheckedGuarantee.sat_iff (g : CheckedGuarantee signature fragment) (σ : Behavior (State V)) :
    g.Sat I ρ σ ↔
      ((g.assumption.toFormula I ρ).Sat σ → (g.guarantee.toFormula I ρ).Sat σ) ∧ ∀ n,
        (∃ τ : Behavior (State V), (∀ i, i < n → τ i = σ i) ∧ (g.assumption.toFormula I ρ).Sat τ) →
          ∃ τ : Behavior (State V), (∀ i, i < n + 1 → τ i = σ i) ∧ (g.guarantee.toFormula I ρ).Sat τ :=
  Iff.rfl

/-- The §10.7 reading of a parsed guarantee through the safety closures of its operands. -/
theorem CheckedGuarantee.sat_iff_closure (g : CheckedGuarantee signature fragment)
    (σ : Behavior (State V)) :
    g.Sat I ρ σ ↔
      ((g.assumption.toFormula I ρ).Sat σ → (g.guarantee.toFormula I ρ).Sat σ) ∧ ∀ n,
        σ.PrefixSat n (Behavior.closure (g.assumption.toFormula I ρ).Sat) →
          σ.PrefixSat (n + 1) (Behavior.closure (g.guarantee.toFormula I ρ).Sat) :=
  guarantees.iff_closure

end
end Silmaril.Logic.Temporal.TLA.DataElab.Temporal
