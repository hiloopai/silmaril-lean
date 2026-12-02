module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.GroundRuntime.Defs

public section

namespace Silmaril.Milawa.ClauseRewrite.Live.GroundRuntime.Proofs

open Level8.Ground

theorem attempt_of_run {ctx : Context} {depth : Nat} {term : Term} {value : Object}
    {evaluation : Evaluation ctx term value}
    (run : Evaluation.run ctx depth term = some ⟨value, evaluation⟩) :
    attempt ctx depth term = some (some value) := by
  rw [attempt.eq_def, run]

theorem attempt_join (ctx : Context) (depth : Nat) (term : Term) :
    (attempt ctx depth term).join = (Evaluation.run ctx depth term).map Sigma.fst := by
  rw [attempt.eq_def]
  split
  · rename_i value evaluation run
    rw [run]
    rfl
  · rename_i run
    rw [run]
    have drop (status : Option Unit) : (status.map (fun _ => (none : Option Object))).join = none := by
      cases status <;> rfl
    exact drop _

private theorem option_eq_of_join {result : Attempt} {value : Object}
    (h : result.join = some value) : result = some (some value) := by
  cases result with
  | none => simp at h
  | some inner => simpa using h

theorem attemptArgs_join (ctx : Context) (depth : Nat) (args : Arguments) :
    (attemptArgs ctx depth args).join = (EvaluatedArguments.run ctx depth args).map Sigma.fst := by
  cases args with
  | nil =>
    rw [attemptArgs.eq_def, EvaluatedArguments.run.eq_def]
    rfl
  | cons head tail =>
    have ih := attemptArgs_join ctx depth tail
    rw [attemptArgs.eq_def, EvaluatedArguments.run.eq_def]
    have h := attempt_join ctx depth head
    cases tailRun : EvaluatedArguments.run ctx depth tail <;>
      cases headRun : Evaluation.run ctx depth head <;>
      cases tailTry : attemptArgs ctx depth tail <;>
      cases headTry : attempt ctx depth head <;> simp_all [Option.join] <;> rfl
termination_by sizeOf args
decreasing_by simp_wf; omega

private theorem run_call_map (ctx : Context) (depth : Nat) (name : String) (args : Arguments)
    (ordinary : name ≠ "IF") (formed : termAtArity ctx (.call name args) = true) :
    (Evaluation.run ctx (depth + 1) (.call name args)).map Sigma.fst =
      ((EvaluatedArguments.run ctx (depth + 1) args).map Sigma.fst).bind fun values =>
        match initialArities.lookup name with
        | some arity => if arity == values.length then Level1.baseEval name values else none
        | none =>
          ((ctx.definitions.find? fun defn => defn.name == name).filter fun defn =>
            defn.formals.length == values.length && definitionGuard ctx defn).bind fun defn =>
              (Evaluation.run ctx depth (defn.body.substitute (bindValues defn.formals values))).map Sigma.fst := by
  rw [Evaluation.run.eq_def]
  simp only [formed, ↓reduceDIte]
  split
  · exact (ordinary rfl).elim
  · cases EvaluatedArguments.run ctx (depth + 1) args with
    | none => rfl
    | some result =>
      rcases result with ⟨values, evaluated⟩
      simp only [Option.map_some, Option.bind_some, Option.bind_eq_bind]
      split
      · rename_i primitive
        rw [primitive]
        split
        · split <;> simp [*]
        · simp [*]
      · rename_i primitive
        rw [primitive]
        simp only
        split
        · rename_i found
          simp [found]
        · rename_i found
          simp only [found, Option.filter_some]
          split
          · rename_i live
            split
            · rename_i count
              simp [live, count]
              cases Evaluation.run ctx depth (Term.substitute (bindValues _ values) _) <;> rfl
            · rename_i count
              simp [count]
          · rename_i live
            simp [live]

private theorem baseEval_overflow {name : String} {values : List Object}
    (error : addOverflows name values = true) : Level1.baseEval name values = none := by
  unfold addOverflows at error
  split at error
  · simp [Level1.baseEval, Nat.not_lt.mpr (of_decide_eq_true error)]
  · contradiction

private theorem join_after_args {α : Type} (args : Option (Option α)) (next : α → Attempt) :
    (args.bind fun values => values.elim (some none) next).join =
      args.join.bind fun values => (next values).join := by
  cases args with
  | none => rfl
  | some values => cases values <;> rfl

private theorem map_after_args {α : Type} (args : Option (Option α)) (next : α → Attempt) :
    (args.bind fun values => values.elim (some none) next).map (fun _ => (none : Option Object)) =
      (args.bind fun values => values.elim (some ()) (fun vals => (next vals).map (fun _ => ()))).map
        (fun _ => (none : Option Object)) := by
  cases args with
  | none => rfl
  | some values =>
    cases values with
    | none => rfl
    | some values => cases done : next values <;> simp [done]

private theorem forget_of_join_none (result : Attempt) (h : result.join = none) :
    result.map (fun _ => (none : Option Object)) = result := by
  cases result with
  | none => rfl
  | some value => simp_all

theorem attempt_call (ctx : Context) (depth : Nat) (name : String) (args : Arguments)
    (ordinary : name ≠ "IF") (formed : termAtArity ctx (.call name args) = true) :
    attempt ctx (depth + 1) (.call name args) =
      (attemptArgs ctx (depth + 1) args).bind fun result => result.elim (some none) fun values =>
      match initialArities.lookup name with
      | some arity =>
        if arity == values.length then
          if addOverflows name values then none else some (Level1.baseEval name values)
        else some none
      | none =>
        match ctx.definitions.find? (fun entry => entry.name == name) with
        | none => some none
        | some defn =>
          if defn.formals.length == values.length && definitionGuard ctx defn then
            attempt ctx depth (defn.body.substitute (bindValues defn.formals values))
          else some none := by
  let next (values : List Object) : Attempt :=
    match initialArities.lookup name with
    | some arity =>
      if arity == values.length then
        if addOverflows name values then none else some (Level1.baseEval name values)
      else some none
    | none =>
      match ctx.definitions.find? (fun entry => entry.name == name) with
      | none => some none
      | some defn =>
        if defn.formals.length == values.length && definitionGuard ctx defn then
          attempt ctx depth (defn.body.substitute (bindValues defn.formals values))
        else some none
  let recurse := (attemptArgs ctx (depth + 1) args).bind fun result => result.elim (some none) next
  change _ = recurse
  have projection : recurse.join = (Evaluation.run ctx (depth + 1) (.call name args)).map Sigma.fst := by
    refine (join_after_args (attemptArgs ctx (depth + 1) args) next).trans ?_
    rw [attemptArgs_join, run_call_map ctx depth name args ordinary formed]
    congr
    funext values
    unfold next
    split
    · split
      · split
        · rename_i over
          rw [baseEval_overflow over]
          rfl
        · rfl
      · rfl
    · cases ctx.definitions.find? (fun e => e.name == name) with
      | none => rfl
      | some defn =>
        simp only [Option.filter_some]
        split <;> simp [*, attempt_join]
  rw [attempt.eq_def]
  split
  · rename_i value _ run
    exact (option_eq_of_join (by simpa only [run, Option.map_some] using projection)).symm
  · rename_i run
    have miss : recurse.join = none := by simpa only [run, Option.map_none] using projection
    rw [← forget_of_join_none recurse miss]
    refine Eq.trans ?_ (map_after_args (attemptArgs ctx (depth + 1) args) next).symm
    simp only [Nat.succ_ne_zero, ↓reduceDIte]
    split
    · contradiction
    · contradiction
    · rename_i eq
      exact (ordinary (Term.call.inj eq).1).elim
    · rename_i name' args' _ eq
      obtain ⟨rfl, rfl⟩ := Term.call.inj eq
      congr 1
      change (attemptArgs ctx (depth + 1) args).bind _ = (attemptArgs ctx (depth + 1) args).bind _
      congr 1
      funext vals
      cases vals with
      | none => rfl
      | some values =>
        unfold next
        cases primitive : initialArities.lookup name with
        | some arity =>
          by_cases count : (arity == values.length) = true <;>
            by_cases overflow : addOverflows name values = true <;>
            simp_all
        | none =>
          cases found : ctx.definitions.find? (fun e => e.name == name) with
          | none => rfl
          | some defn =>
            by_cases valid : defn.formals.length = values.length ∧ definitionGuard ctx defn = true
            · cases body : attempt ctx depth (defn.body.substitute (bindValues defn.formals values)) <;>
                simp_all [Option.bind_eq_bind]
            · simp only [Bool.and_eq_true, beq_iff_eq, ite_eq_right valid, Option.elim, Option.map_some]
              rfl
    · contradiction

theorem attempt_if (ctx : Context) (depth : Nat) (test yes no : Term)
    (formed : termAtArity ctx (ifApplication test yes no) = true) :
    attempt ctx (depth + 1) (ifApplication test yes no) =
      (attempt ctx (depth + 1) test).bind fun result => result.elim (some none) fun value =>
        if value == .nil then attempt ctx (depth + 1) no else attempt ctx (depth + 1) yes := by
  let next (value : Object) :=
    if value == .nil then attempt ctx (depth + 1) no else attempt ctx (depth + 1) yes
  let recurse := (attempt ctx (depth + 1) test).bind fun result => result.elim (some none) next
  change _ = recurse
  have projection : recurse.join =
      (Evaluation.run ctx (depth + 1) (ifApplication test yes no)).map Sigma.fst := by
    refine (join_after_args (attempt ctx (depth + 1) test) next).trans ?_
    rw [attempt_join]
    conv => rhs; rw [ifApplication, Evaluation.run.eq_def]
    simp only [show termAtArity ctx (.call "IF" (.cons test (.cons yes (.cons no .nil)))) = true
      from formed, ↓reduceDIte]
    cases tested : Evaluation.run ctx (depth + 1) test with
    | none => rfl
    | some outcome =>
      rcases outcome with ⟨value, evaluation⟩
      by_cases nil : value = .nil
      · subst value
        cases branch : Evaluation.run ctx (depth + 1) no <;>
          simp [next, attempt_join, branch, Option.bind_eq_bind]
      · cases branch : Evaluation.run ctx (depth + 1) yes <;>
          simp [next, nil, attempt_join, branch, Option.bind_eq_bind]
  rw [attempt.eq_def]
  split
  · rename_i value _ run
    exact (option_eq_of_join (by simpa only [run, Option.map_some] using projection)).symm
  · rename_i run
    have miss : recurse.join = none := by simpa only [run, Option.map_none] using projection
    rw [← forget_of_join_none recurse miss]
    refine Eq.trans ?_ (map_after_args (attempt ctx (depth + 1) test) next).symm
    simp only [Nat.succ_ne_zero, ↓reduceDIte, ifApplication]
    cases tested : attempt ctx (depth + 1) test with
    | none => rfl
    | some outcome =>
      cases outcome with
      | none => rfl
      | some value =>
        by_cases nil : value = .nil
        · subst value
          cases branch : attempt ctx (depth + 1) no <;> simp [next, branch, Option.bind_eq_bind]
        · cases branch : attempt ctx (depth + 1) yes <;> simp [next, nil, branch, Option.bind_eq_bind]

theorem attempt_lambda (ctx : Context) (depth : Nat) (formals : List String) (body : Term)
    (args : Arguments) (formed : termAtArity ctx (.lambda formals body args) = true) :
    attempt ctx (depth + 1) (.lambda formals body args) =
      (attemptArgs ctx (depth + 1) args).bind fun result => result.elim (some none) fun values =>
        attempt ctx depth (body.substitute (bindValues formals values)) := by
  let next (values : List Object) := attempt ctx depth (body.substitute (bindValues formals values))
  let recurse := (attemptArgs ctx (depth + 1) args).bind fun result => result.elim (some none) next
  change _ = recurse
  have projection : recurse.join = (Evaluation.run ctx (depth + 1) (.lambda formals body args)).map Sigma.fst := by
    refine (join_after_args (attemptArgs ctx (depth + 1) args) next).trans ?_
    rw [attemptArgs_join, Evaluation.run.eq_def]
    simp only [formed, ↓reduceDIte]
    cases EvaluatedArguments.run ctx (depth + 1) args with
    | none => rfl
    | some outcome =>
      rcases outcome with ⟨values, evaluated⟩
      cases branch : Evaluation.run ctx depth (body.substitute (bindValues formals values)) <;>
        simp [next, attempt_join, branch, Option.bind_eq_bind]
  rw [attempt.eq_def]
  split
  · rename_i value _ run
    exact (option_eq_of_join (by simpa only [run, Option.map_some] using projection)).symm
  · rename_i run
    have miss : recurse.join = none := by simpa only [run, Option.map_none] using projection
    rw [← forget_of_join_none recurse miss]
    refine Eq.trans ?_ (map_after_args (attemptArgs ctx (depth + 1) args) next).symm
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    cases attemptArgs ctx (depth + 1) args with
    | none => rfl
    | some outcome =>
      cases outcome with
      | none => rfl
      | some value =>
        cases branch : attempt ctx depth (body.substitute (bindValues formals value)) <;>
          simp [next, branch, Option.bind_eq_bind]

theorem attempt_add {ctx : Context} {depth : Nat} {args : Arguments} {left right : Object}
    (formed : termAtArity ctx (.call "+" args) = true)
    (values : attemptArgs ctx (depth + 1) args = some (some [left, right])) :
    attempt ctx (depth + 1) (.call "+" args) =
      if left.natFix + right.natFix < 1073741824 then some (some (.nat (left.natFix + right.natFix)))
      else none := by
  rw [attempt_call ctx depth "+" args (by decide) formed, values]
  have plus : initialArities.lookup "+" = some 2 := by decide
  by_cases bound : left.natFix + right.natFix < 1073741824
  · simp [plus, addOverflows, Level1.baseEval, bound, Nat.not_le_of_lt bound]
  · simp [plus, addOverflows, bound, Nat.le_of_not_gt bound]

end Silmaril.Milawa.ClauseRewrite.Live.GroundRuntime.Proofs
