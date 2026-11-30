module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Defs
public import Cslib.Foundations.Relation.RelatesInSteps
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Bridge

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs

open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Relation (RelatesInSteps)
open leftmostStep (height search)

private theorem countRedexes_app (fn arg : CSLibTerm) :
    countRedexes (.app fn arg) = fn.countRedexes + arg.countRedexes +
      (if fn.IsAbs then 1 else 0) := by
  cases fn <;> grind [countRedexes, IsAbs]

private theorem betaAt_lt_countRedexes {i : Nat} {source target : CSLibTerm}
    (h : BetaAt i source target) : i < source.countRedexes := by
  induction h with
  | outer => simp [countRedexes]
  | appL _ ih | appR _ ih => rw [countRedexes_app]; omega
  | abs xs _ ih =>
    obtain ⟨name, fresh⟩ := Cslib.fresh_exists xs
    simpa only [countRedexes, countRedexes_open_fvar] using ih name fresh

private theorem betaAt_deterministic {i : Nat} {source target : CSLibTerm}
    (h : BetaAt i source target) {j : Nat} {other : CSLibTerm}
    (h' : BetaAt j source other) (index : i = j) : target = other := by
  induction h generalizing j other with
  | outer =>
    cases h' with
    | outer => rfl
    | appL => simp [IsAbs.abs] at index
    | appR => simp [IsAbs.abs] at index
  | appL step ih =>
    cases h' with
    | outer => simp [IsAbs.abs] at index
    | appL step' =>
      have eq := ih step' (by omega)
      rw [eq]
    | appR =>
      have := betaAt_lt_countRedexes step
      omega
  | appR step ih =>
    cases h' with
    | outer => simp [IsAbs.abs] at index
    | appL step' =>
      have := betaAt_lt_countRedexes step'
      omega
    | appR step' =>
      have eq := ih step' (by omega)
      rw [eq]
  | @abs _ _ target xs _ ih =>
    cases h' with
    | abs ys step' =>
      rename_i other
      obtain ⟨name, fresh⟩ := Cslib.fresh_exists (xs ∪ ys ∪ target.fv ∪ other.fv)
      simp only [Finset.mem_union, not_or] at fresh
      have eq := ih name fresh.1.1.1 (step' name fresh.1.1.2) index
      rw [open_injective name target other fresh.1.2 fresh.2 eq]

private theorem fullBeta_not_normal {source target : CSLibTerm} (h : FullBeta source target) :
    ¬ source.BetaNormal := by
  intro normal
  change source.countRedexes = 0 at normal
  induction h with
  | base h => cases h; simp [countRedexes] at normal
  | appL _ _ ih | appR _ _ ih =>
    rw [countRedexes_app] at normal
    exact ih (by omega)
  | abs xs _ ih =>
    obtain ⟨name, fresh⟩ := Cslib.fresh_exists xs
    apply ih name fresh
    rwa [countRedexes_open_fvar]

private theorem height_openRec_fvar (term : CSLibTerm) (index name : Nat) :
    height (openRec index (.fvar name) term) = height term := by
  induction term generalizing index with
  | bvar => rw [openRec_bvar]; split <;> rfl
  | fvar => rfl
  | abs _ ih => simp [openRec_abs, height, ih]
  | app _ _ ihFn ihArg => simp [openRec_app, height, ihFn, ihArg]

private theorem search_app_of_not_isAbs (fuel : Nat) (fn arg : CSLibTerm)
    (h : ¬ fn.IsAbs) :
    search (fuel + 1) (.app fn arg) =
      match search fuel fn with
      | some fn' => some (.app fn' arg)
      | none => (search fuel arg).map ((fun arg' => .app fn arg')) := by
  cases fn with
  | abs => exact (h (.abs _)).elim
  | bvar | fvar | app => rfl

private theorem search_spec {fuel : Nat} {source : CSLibTerm}
    (bound : height source ≤ fuel) :
    match search fuel source with
    | none => source.BetaNormal
    | some target => source.LC → BetaAt 0 source target := by
  induction fuel generalizing source with
  | zero => cases source <;> simp [height] at bound
  | succ fuel ih =>
    cases source with
    | bvar | fvar => rfl
    | abs body =>
      let name := Cslib.fresh body.fv
      have smaller : height (body.open' (.fvar name)) ≤ fuel := by
        rw [open', height_openRec_fvar]
        exact Nat.le_of_succ_le_succ bound
      have recBody := ih smaller
      change (match (search fuel (body.open' (.fvar name))).map
          (fun next => (abs (Var := Nat)) (next.closeRec 0 name)) with
        | none => ((abs (Var := Nat)) body).BetaNormal
        | some next => ((abs (Var := Nat)) body).LC → BetaAt 0 (.abs body) next)
      cases hs : search fuel (body.open' (.fvar name)) with
      | none =>
        rw [hs] at recBody
        change body.countRedexes = 0
        simpa only [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaNormal,
          countRedexes_open_fvar] using recBody
      | some next =>
        rw [hs] at recBody
        intro lc
        have opened : (body.open' (.fvar name)).LC := beta_lc lc (.fvar name)
        have step := (recBody opened).abs_close (x := name) opened
        change BetaAt 0 (abs (closeRec 0 name (openRec 0 (.fvar name) body)))
          (abs (closeRec 0 name next)) at step
        rw [← open_close name body 0 (Cslib.fresh_notMem body.fv)] at step
        exact step
    | app fn arg =>
      by_cases absFn : fn.IsAbs
      · cases absFn
        intro lc
        cases lc with
        | app lcFn lcArg => exact .outer lcFn lcArg
      · rw [search_app_of_not_isAbs _ _ _ absFn]
        have parts : max (height fn) (height arg) ≤ fuel := Nat.le_of_succ_le_succ bound
        have recFn := ih ((le_max_left _ _).trans parts)
        cases hf : search fuel fn with
        | some next =>
          rw [hf] at recFn
          intro lc
          cases lc with
          | app lcFn _ => exact (recFn lcFn).appNoAbsL absFn
        | none =>
          rw [hf] at recFn
          have recArg := ih ((le_max_right _ _).trans parts)
          cases ha : search fuel arg with
          | none =>
            rw [ha] at recArg
            change countRedexes (.app fn arg) = 0
            simp [countRedexes_app, absFn, show fn.countRedexes = 0 from recFn,
              show arg.countRedexes = 0 from recArg]
          | some next =>
            rw [ha] at recArg
            intro lc
            cases lc with
            | app _ lcArg => exact (recArg lcArg).app_r_cong recFn absFn

public theorem leftmostStep_eq_some_iff {source target : Term} :
    leftmostStep source = some target ↔
      Closed source ∧ Leftmost (toCSLib source) (toCSLib target) := by
  by_cases closed : Closed source
  · let term := toCSLib source
    have lc : term.LC := (closed_iff_lc source).mp closed
    have spec := search_spec (source := term) (Nat.le_refl (height term))
    simp only [leftmostStep, closed, ite_true, true_and]
    change (search (height term) term).bind fromCSLib = some target ↔
      Leftmost term (toCSLib target)
    cases step : search (height term) term with
    | none =>
      rw [step] at spec
      exact ⟨by simp, fun h => (fullBeta_not_normal (h.to_step lc) spec).elim⟩
    | some output =>
      rw [step] at spec
      change fromCSLib output = some target ↔ Leftmost term (toCSLib target)
      rw [fromCSLib_eq_some_iff]
      exact ⟨fun h => h.symm ▸ spec lc, fun h => betaAt_deterministic h (spec lc) rfl⟩
  · simp [leftmostStep, closed]

public theorem leftmostStep_betaStep {source target : Term}
    (h : leftmostStep source = some target) : BetaStep source target := by
  obtain ⟨closed, step⟩ := leftmostStep_eq_some_iff.mp h
  exact step.to_step ((closed_iff_lc source).mp closed)

public theorem leftmostStep_eq_none_iff {source : Term} (closed : Closed source) :
    leftmostStep source = none ↔ BetaNormal source := by
  let term := toCSLib source
  have lc : term.LC := (closed_iff_lc source).mp closed
  have spec := search_spec (source := term) (Nat.le_refl (height term))
  simp only [leftmostStep, ite_eq_left closed]
  change (search (height term) term).bind fromCSLib = none ↔ term.BetaNormal
  cases step : search (height term) term with
  | none =>
    rw [step] at spec
    simp [spec]
  | some output =>
    rw [step] at spec
    have beta := (spec lc).to_step lc
    have noFree := Finset.subset_empty.mp ((FullBeta.step_not_fv beta).trans_eq (toCSLib_fv source))
    obtain ⟨result, encodes⟩ := (exists_toCSLib_iff _).mpr noFree
    change fromCSLib output = none ↔ term.BetaNormal
    rw [fromCSLib_eq_some_iff.mpr encodes]
    simp [fullBeta_not_normal beta]

public theorem betaNormal_iff_no_betaStep {term : Term} (closed : Closed term) :
    BetaNormal term ↔ ∀ next, ¬ BetaStep term next := by
  refine ⟨fun h _ step => fullBeta_not_normal step h, fun h => ?_⟩
  apply (leftmostStep_eq_none_iff closed).mp
  cases step : leftmostStep term with
  | none => rfl
  | some next => exact (h next (leftmostStep_betaStep step)).elim

private theorem betaSteps_eq_of_normal {source target : Term}
    (steps : BetaSteps source target) (normal : BetaNormal source) : source = target := by
  induction steps with
  | refl => rfl
  | tail _ step ih => exact False.elim (fullBeta_not_normal step (ih ▸ normal))

public theorem betaNormal_unique {source first second : Term}
    (firstSteps : BetaSteps source first) (secondSteps : BetaSteps source second)
    (firstNormal : BetaNormal first) (secondNormal : BetaNormal second) : first = second := by
  obtain ⟨_, left, right⟩ := betaStep_confluent firstSteps secondSteps
  exact (betaSteps_eq_of_normal left firstNormal).trans (betaSteps_eq_of_normal right secondNormal).symm

public theorem runFor_closed {source target : Term} {steps : Nat}
    (h : runFor steps source = some target) (closed : Closed source) : Closed target := by
  induction steps generalizing source with
  | zero => exact (Option.some.inj h) ▸ closed
  | succ n ih =>
    obtain ⟨mid, step, rest⟩ := Option.bind_eq_some_iff.mp h
    exact ih rest (betaStep_closed (leftmostStep_betaStep step)).2

private theorem runFor_succ_tail (steps : Nat) (source : Term) :
    runFor (steps + 1) source = (runFor steps source).bind leftmostStep := by
  induction steps generalizing source with
  | zero =>
    change (leftmostStep source).bind some = leftmostStep source
    cases leftmostStep source <;> rfl
  | succ n ih =>
    change (leftmostStep source).bind (runFor (n + 1)) =
      ((leftmostStep source).bind (runFor n)).bind leftmostStep
    cases leftmostStep source with
    | none => rfl
    | some mid => exact ih mid

private theorem liftLeftmost {source : Term} {target : CSLibTerm} {n : Nat}
    (path : RelatesInSteps Leftmost (toCSLib source) target n) (closed : Closed source) :
    ∃ term, toCSLib term = target ∧ runFor n source = some term := by
  induction path with
  | refl => exact ⟨source, rfl, rfl⟩
  | tail _ _ _ _ step ih =>
    obtain ⟨mid, rfl, ran⟩ := ih
    have good := runFor_closed ran closed
    have beta := step.to_step ((closed_iff_lc mid).mp good)
    have noFree := Finset.subset_empty.mp ((FullBeta.step_not_fv beta).trans_eq (toCSLib_fv mid))
    obtain ⟨term, rfl⟩ := (exists_toCSLib_iff _).mpr noFree
    refine ⟨term, rfl, ?_⟩
    rw [runFor_succ_tail, ran]
    exact leftmostStep_eq_some_iff.mpr ⟨good, step⟩

public theorem runFor_eq_some_iff {source target : Term} {steps : Nat} (closed : Closed source) :
    runFor steps source = some target ↔
      RelatesInSteps Leftmost (toCSLib source) (toCSLib target) steps := by
  constructor
  · induction steps generalizing source with
    | zero =>
      intro h
      cases Option.some.inj h
      exact .refl _
    | succ n ih =>
      intro h
      obtain ⟨mid, step, rest⟩ := Option.bind_eq_some_iff.mp h
      exact (ih (betaStep_closed (leftmostStep_betaStep step)).2 rest).head _ _ _ _
        (leftmostStep_eq_some_iff.mp step).2
  · intro path
    obtain ⟨term, encodes, ran⟩ := liftLeftmost path closed
    cases toCSLib_injective encodes
    exact ran

public theorem exists_haltsIn_iff {source target : Term} :
    (∃ steps, HaltsIn source steps target) ↔
      Closed source ∧ BetaSteps source target ∧ BetaNormal target := by
  constructor
  · rintro ⟨steps, closed, ran, normal⟩
    refine ⟨closed, ?_, normal⟩
    induction steps generalizing source with
    | zero => cases Option.some.inj ran; exact .refl
    | succ n ih =>
      obtain ⟨mid, step, rest⟩ := Option.bind_eq_some_iff.mp ran
      have beta := leftmostStep_betaStep step
      exact (ih (betaStep_closed beta).2 rest).head beta
  · rintro ⟨closed, reduction, normal⟩
    have left := Leftmost.normalization ((closed_iff_lc source).mp closed)
      (betaSteps_toCSLib reduction) normal
    obtain ⟨steps, path⟩ := left.relatesInSteps
    exact ⟨steps, closed, (runFor_eq_some_iff closed).mpr path, normal⟩

public theorem halts_iff_exists_betaNormal {term : Term} :
    Halts term ↔ Closed term ∧ ∃ result, BetaSteps term result ∧ BetaNormal result := by
  constructor
  · rintro ⟨n, result, h⟩
    obtain ⟨closed, steps, normal⟩ := exists_haltsIn_iff.mp ⟨n, h⟩
    exact ⟨closed, result, steps, normal⟩
  · rintro ⟨closed, result, steps, normal⟩
    obtain ⟨n, h⟩ := exists_haltsIn_iff.mpr ⟨closed, steps, normal⟩
    exact ⟨n, result, h⟩

public theorem haltsIn_unique {source first second : Term} {n m : Nat}
    (h : HaltsIn source n first) (h' : HaltsIn source m second) : n = m ∧ first = second := by
  induction n generalizing source m with
  | zero =>
    obtain ⟨closed, ran, normal⟩ := h
    cases Option.some.inj ran
    cases m with
    | zero => exact ⟨rfl, Option.some.inj h'.2.1⟩
    | succ m =>
      have ran' := h'.2.1
      rw [runFor, (leftmostStep_eq_none_iff closed).mpr normal] at ran'
      cases ran'
  | succ n ih =>
    cases m with
    | zero =>
      obtain ⟨closed, ran', normal⟩ := h'
      cases Option.some.inj ran'
      have ran := h.2.1
      rw [runFor, (leftmostStep_eq_none_iff closed).mpr normal] at ran
      cases ran
    | succ m =>
      obtain ⟨mid, step, rest⟩ := Option.bind_eq_some_iff.mp h.2.1
      obtain ⟨mid', step', rest'⟩ := Option.bind_eq_some_iff.mp h'.2.1
      cases Option.some.inj (step.symm.trans step')
      have good := (betaStep_closed (leftmostStep_betaStep step)).2
      obtain ⟨cost, result⟩ := ih ⟨good, rest, h.2.2⟩ ⟨good, rest', h'.2.2⟩
      exact ⟨congrArg Nat.succ cost, result⟩

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs
