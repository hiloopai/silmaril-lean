module

public import Silmaril.Logic.Milawa.Admission.Extension.Defs
import Silmaril.Proofs.Logic.Milawa.Admission
import Silmaril.Logic.Milawa.Admission.Thms

public section

namespace Silmaril.Milawa.Admission.Proofs

variable {name : String} {before after : Interpretation}

mutual
  theorem eval_agrees
      (agree : ∀ target, target ≠ name → ∀ args, after target args = before target args)
      (env : Valuation) (term : Term) (absent : term.mentions name = false) :
      term.eval after env = term.eval before env := by
    cases term with
    | var | quote => rfl
    | call target args =>
      simp only [Term.mentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at absent
      simp only [Term.eval, evalArgs_agrees agree env args absent.2, agree target absent.1]
    | lambdaApp formals body args =>
      simp only [Term.mentions, Bool.or_eq_false_iff] at absent
      simp only [Term.eval, evalArgs_agrees agree env args absent.2]
      exact eval_agrees agree _ body absent.1

  theorem evalArgs_agrees
      (agree : ∀ target, target ≠ name → ∀ args, after target args = before target args)
      (env : Valuation) (args : Arguments) (absent : args.mentions name = false) :
      Term.evalArgs after env args = Term.evalArgs before env args := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Arguments.mentions, Bool.or_eq_false_iff] at absent
      simp only [Term.evalArgs, eval_agrees agree env head absent.1, evalArgs_agrees agree env tail absent.2]
end

theorem holds_agrees
    (agree : ∀ target, target ≠ name → ∀ args, after target args = before target args)
    (env : Valuation) (formula : Formula) (absent : formula.mentions name = false) :
    formula.holds after env ↔ formula.holds before env := by
  induction formula with
  | pequal left right =>
    simp only [Formula.mentions, Bool.or_eq_false_iff] at absent
    simp only [Formula.holds, eval_agrees agree env left absent.1, eval_agrees agree env right absent.2]
  | pnot arg ih => exact not_congr (ih absent)
  | por left right ihLeft ihRight =>
    simp only [Formula.mentions, Bool.or_eq_false_iff] at absent
    exact or_congr (ihLeft absent.1) (ihRight absent.2)

variable {arityCheck : String → Nat → Bool}

mutual
  theorem term_absent (unbound : ∀ count, arityCheck name count = false)
      (term : Term) (formed : term.wellFormed arityCheck = true) : term.mentions name = false := by
    cases term with
    | var | quote => rfl
    | call target args =>
      have different : target ≠ name := by
        intro same
        subst target
        simp [Term.wellFormed, unbound] at formed
      simp only [Term.wellFormed, Bool.and_eq_true] at formed
      simp [Term.mentions, different, args_absent unbound args formed.2]
    | lambdaApp formals body args =>
      simp only [Term.wellFormed, Bool.and_eq_true] at formed
      simp [Term.mentions, term_absent unbound body formed.1.2, args_absent unbound args formed.2]

  private theorem args_absent (unbound : ∀ count, arityCheck name count = false)
      (args : Arguments) (formed : Term.wellFormedArgs arityCheck args = true) :
      args.mentions name = false := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Term.wellFormedArgs, Bool.and_eq_true] at formed
      simp [Arguments.mentions, term_absent unbound head formed.1, args_absent unbound tail formed.2]
end

theorem formula_absent (unbound : ∀ count, arityCheck name count = false)
    (formula : Formula) (formed : formula.wellFormed arityCheck = true) :
    formula.mentions name = false := by
  induction formula with
  | pequal left right =>
    simp only [Formula.wellFormed, Bool.and_eq_true] at formed
    simp [Formula.mentions, term_absent unbound left formed.1, term_absent unbound right formed.2]
  | pnot arg ih => exact ih formed
  | por left right ihLeft ihRight =>
    simp only [Formula.wellFormed, Bool.and_eq_true] at formed
    simp [Formula.mentions, ihLeft formed.1, ihRight formed.2]

theorem assign_signature_agrees (name : String) (arity : Nat) (run : List Object → Object)
    (prior : Interpretation) (target : String) (args : List Object)
    (outside : target ≠ name ∨ args.length ≠ arity) :
    assignSignature name arity run prior target args = prior target args := by
  rcases outside with different | different <;> simp [assignSignature, different]

theorem assign_agrees (event : DefineEvent) (run : List Object → Object) (prior : Interpretation)
    (target : String) (args : List Object)
    (outside : target ≠ event.name ∨ args.length ≠ event.formals.length) :
    event.assign run prior target args = prior target args :=
  assign_signature_agrees event.name event.formals.length run prior target args outside

private theorem base_agrees (agree : ∀ target, target ≠ name → ∀ args, after target args = before target args)
    (excluded : baseFunctions.lookup name = none) (base : before.BaseCompatible) :
    after.BaseCompatible := by
  intro target primitive mapped
  have different : target ≠ name := by
    intro same
    subst target
    simp [excluded] at mapped
  have run := base target primitive mapped
  cases primitive with
  | unary => intro x; rw [agree target different]; exact run x
  | binary => intro x y; rw [agree target different]; exact run x y
  | ternary => intro x y z; rw [agree target different]; exact run x y z

private theorem ordinal_agrees
    (agree : ∀ target, target ≠ name → ∀ args, after target args = before target args)
    (ordp : name ≠ "ORDP") (ordLess : name ≠ "ORD<") (ordinal : before.OrdinalCompatible) :
    after.OrdinalCompatible := by
  constructor
  · intro x
    exact (agree "ORDP" (Ne.symm ordp) _).trans (ordinal.1 x)
  · intro x y
    exact (agree "ORD<" (Ne.symm ordLess) _).trans (ordinal.2 x y)

theorem fresh_arity_absent {name : String} {state : State} {key : DefinitionKey}
    (fresh : state.freshSignature name key = true) :
    state.context.arities.lookup name = none := by
  simp only [State.freshSignature, Bool.and_eq_true, Option.isNone_iff_eq_none] at fresh
  exact fresh.1.1.1.1.1.1

theorem fresh_formulas_absent {name : String} {state : State} {key : DefinitionKey}
    (fresh : state.freshSignature name key = true) {f : Formula}
    (mem : f ∈ state.context.axioms ++ state.context.theorems) :
    f.mentions name = false := by
  simp only [State.freshSignature, Bool.and_eq_true] at fresh
  rcases List.mem_append.mp mem with axiomMem | theoremMem
  · simpa using List.all_eq_true.mp fresh.1.2 f axiomMem
  · simpa using List.all_eq_true.mp fresh.2 f theoremMem

theorem reassigned_signature_model {name : String} {state : State} {key : DefinitionKey}
    {prior : Interpretation} (expectedArity : Nat)
    (run : List Object → Object) (model : state.ValidModel prior)
    (fresh : state.freshSignature name key = true) :
    state.ValidModel (assignSignature name expectedArity run prior) := by
  simp only [State.freshSignature, Bool.and_eq_true, Option.isNone_iff_eq_none,
    bne_iff_ne] at fresh
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, baseFresh⟩, ordpFresh⟩, ordLessFresh⟩, axiomsFresh⟩, thmsFresh⟩ := fresh
  have agree target different args := assign_signature_agrees name expectedArity run prior target args (Or.inl different)
  have preserve (formulas : List Formula)
      (absent : formulas.all (fun f => !f.mentions name) = true)
      (valid : ∀ f ∈ formulas, f.Valid prior) :
      ∀ f ∈ formulas, f.Valid (assignSignature name expectedArity run prior) := by
    intro formula mem env
    have absent' : formula.mentions name = false := by
      simpa using List.all_eq_true.mp absent formula mem
    exact (holds_agrees agree env formula absent').mpr (valid formula mem env)
  have old : state.context.Valid (assignSignature name expectedArity run prior) :=
    ⟨preserve _ axiomsFresh model.1.1, preserve _ thmsFresh model.1.2⟩
  exact ⟨old, base_agrees agree baseFresh model.2.1, ordinal_agrees agree ordpFresh ordLessFresh model.2.2⟩

theorem reassignment_model {event : DefineEvent} {state : State} {prior : Interpretation}
    (run : List Object → Object) (model : state.ValidModel prior)
    (fresh : event.freshSignature state = true) :
    state.ValidModel (event.assign run prior) :=
  reassigned_signature_model event.formals.length run model fresh

theorem assignment_sound {event : DefineEvent} {state next : State} {prior : Interpretation}
    {run : List Object → Object} (model : state.ValidModel prior)
    (fresh : event.freshSignature state = true) (realized : event.Realizes (event.assign run prior))
    (accepted : event.admit state = .ok next) :
    next.context.arities = (event.name, event.formals.length) :: state.context.arities ∧
      next.ValidModel (event.assign run prior) := by
  have preserved := reassignment_model run model fresh
  have arityFresh := fresh_arity_absent
    (name := event.name) (key := .function event.formals event.rawBody) fresh
  exact ⟨define_admit_fresh_arities arityFresh accepted, define_admit_valid preserved.1 realized accepted,
    preserved.2⟩

theorem fresh_sound {event : DefineEvent} {state next : State} {prior : Interpretation}
    (model : state.ValidModel prior) (fresh : event.freshNonrecursive state = true)
    (accepted : event.admit state = .ok next) :
    next.context.arities = (event.name, event.formals.length) :: state.context.arities ∧
      event.Realizes (event.extend prior) ∧ next.ValidModel (event.extend prior) := by
  simp only [DefineEvent.freshNonrecursive, Bool.and_eq_true] at fresh
  obtain ⟨signatureFresh, bodyFresh⟩ := fresh
  have agree (target : String) (different : target ≠ event.name) (args : List Object) :
      event.extend prior target args = prior target args :=
    assign_agrees event _ prior target args (Or.inl different)
  have realized : event.Realizes (event.extend prior) := by
    intro values length
    have eval := eval_agrees agree (bindValues event.formals values) event.body
      (by simpa using bodyFresh)
    simpa [DefineEvent.extend, DefineEvent.assign, assignSignature, length] using eval.symm
  obtain ⟨arities, valid⟩ := assignment_sound model signatureFresh realized accepted
  exact ⟨arities, realized, valid⟩

theorem step_sound {event : Event} {state next : State} {prior updated : Interpretation}
    (model : state.ValidModel prior) (checked : event.admitNonrecursive state prior = .ok (next, updated)) :
    next.ValidModel updated := by
  cases admitted : event.admit state with
  | error => simp [Event.admitNonrecursive, admitted, Bind.bind, Except.bind] at checked
  | ok ready =>
    cases event with
    | verify entry =>
      simp [Event.admitNonrecursive, admitted, Bind.bind, Except.bind,
        Pure.pure, Except.pure] at checked
      obtain ⟨rfl, rfl⟩ := checked
      exact ⟨Event.admit_valid (event := .verify entry) model.1 (fun _ => model.2.1)
        (fun _ => model.2.2) trivial admitted, model.2⟩
    | skolem entry =>
      simp [Event.admitNonrecursive, admitted, Bind.bind, Except.bind, throw] at checked
    | define defn =>
      have defAdmitted : defn.admit state = .ok ready := admitted
      by_cases present : defn.equation ∈ state.context.axioms
      · simp [Event.admitNonrecursive, admitted, present, Bind.bind, Except.bind,
          Pure.pure, Except.pure] at checked
        obtain ⟨rfl, rfl⟩ := checked
        exact ⟨define_admit_duplicate model.1 present defAdmitted, model.2⟩
      · by_cases fresh : defn.freshNonrecursive state = true
        · simp [Event.admitNonrecursive, admitted, present, fresh, Bind.bind, Except.bind,
            Pure.pure, Except.pure] at checked
          obtain ⟨rfl, rfl⟩ := checked
          exact (fresh_sound model fresh defAdmitted).2.2
        · simp [Event.admitNonrecursive, admitted, present, fresh, Bind.bind, Except.bind, throw] at checked

end Silmaril.Milawa.Admission.Proofs
