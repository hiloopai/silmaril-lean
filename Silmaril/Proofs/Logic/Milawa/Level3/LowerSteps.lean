module

public import Silmaril.Logic.Milawa.Level3.Context.Thms
public import Silmaril.Logic.Milawa.Level2.Thms
public import Silmaril.Logic.Milawa.Level1.Thms

public section

namespace Silmaril.Milawa.Level3.Proofs

theorem arity_of_context {ctx : Context} (ready : SourceContext ctx)
    (name : String) (arity : Nat) (mem : (name, arity) ∈ requiredArities) :
    ctx.hasArity name arity = true := by
  simp [Context.hasArity, ready.arities (name, arity) mem]

theorem term_syntax_of_arity {ctx : Context} {t : Term}
    (wf : t.wellFormed ctx.hasArity (fun _ => true) = true) : t.syntaxOk = true := by
  have fWf : (Formula.pequal t t).wellFormed ctx.hasArity = true := by
    simp [Formula.wellFormed, wf]
  have result := Level2.syntax_of_arity fWf
  simpa [Formula.syntaxOk, Formula.wellFormed, Term.syntaxOk] using result

theorem substitution_of_arity {ctx : Context} {sigma : Substitution}
    (wf : ∀ p ∈ sigma, variableName p.1 = true ∧
      p.2.wellFormed ctx.hasArity (fun _ => true) = true) : substitutionOk sigma = true := by
  simp only [substitutionOk, List.all_eq_true, Prod.forall, Bool.and_eq_true]
  intro name term mem
  exact ⟨(wf (name, term) mem).1, term_syntax_of_arity (wf (name, term) mem).2⟩

theorem axiom_leaf {ctx : Context} (ready : SourceContext ctx) (f : Formula)
    (mem : f ∈ requiredAxioms) (wf : f.wellFormed ctx.hasArity = true) :
    Level1.Derives ctx f :=
  .step (method := .axiom) (premises := []) (extras := .none)
    (by simp [Level1.step, Level2.syntax_of_arity wf, wf, ready.axioms f mem]) (by simp)

theorem theorem_leaf {ctx : Context} (ready : SourceContext ctx) (f : Formula)
    (mem : f ∈ requiredTheorems) (wf : f.wellFormed ctx.hasArity = true) :
    Level1.Derives ctx f :=
  .step (method := .theorem) (premises := []) (extras := .none)
    (by simp [Level1.step, Level2.syntax_of_arity wf, wf, ready.theorems f mem]) (by simp)

theorem instantiate {ctx : Context} {f result : Formula}
    (input : Level1.Derives ctx f) (sigma : Substitution)
    (shape : f.substitute sigma = result) (sigmaOk : substitutionOk sigma = true)
    (wf : result.wellFormed ctx.hasArity = true) : Level1.Derives ctx result := by
  apply Level1.Derives.step (method := .instantiation) (premises := [f])
    (extras := .substitution sigma)
  · simp [Level1.step, Level2.syntax_of_arity wf, wf, sigmaOk, shape]
  · simpa using input

theorem expansion {ctx : Context} {p q : Formula} (child : Level1.Derives ctx q)
    (wf : (Formula.por p q).wellFormed ctx.hasArity = true) :
    Level1.Derives ctx (.por p q) := by
  apply Level1.Derives.step (method := .expansion) (premises := [q]) (extras := .none)
  · have pwf : p.wellFormed ctx.hasArity = true := by
      simp only [Formula.wellFormed, Bool.and_eq_true] at wf
      exact wf.1
    simp [Level1.step, Level2.syntax_of_arity wf, pwf]
  · simpa using child

theorem associativity {ctx : Context} {p q r : Formula}
    (child : Level1.Derives ctx (.por p (.por q r)))
    (wf : (Formula.por (.por p q) r).wellFormed ctx.hasArity = true) :
    Level1.Derives ctx (.por (.por p q) r) := by
  apply Level1.Derives.step (method := .associativity) (premises := [.por p (.por q r)])
    (extras := .none)
  · simp [Level1.step, Level2.syntax_of_arity wf]
  · simpa using child

theorem equal_distinct_quotes {ctx : Context} (ready : SourceContext ctx)
    (a b : Object) (different : a ≠ b) :
    Level1.Derives ctx (.pequal (.call "EQUAL" (.ofList [.quote a, .quote b])) (.quote .nil)) := by
  have ar := arity_of_context ready "EQUAL" 2 (by decide)
  have beq : (a == b) = false := by simpa using different
  apply Level1.Derives.step (method := .baseEval) (premises := []) (extras := .none)
  · simp [Level1.step, Formula.syntaxOk, Formula.wellFormed, Term.wellFormed, Arguments.ofList,
      Arguments.length, Arguments.wellFormed, functionName, Arguments.quoted,
      Level1.baseEval, Object.bool, beq, ar]
  · simp

theorem commute_or {ctx : Context} {a b : Formula}
    (child0 : Level1.Derives ctx (.por a b))
    (wf : ((.por b a) : Formula).wellFormed ctx.hasArity = true) :
    Level1.Derives ctx (.por b a) := by
  let env : Nat → Formula := fun
    | 0 => a
    | 1 => b
    | _ => a
  apply Level2.derives_of_shape Level2.shape_commute_or env wf
  · simp [env]
  · intro f mem
    simp [Level2.Pattern.substitute, env] at mem
    subst f; exact child0

theorem disjoined_commute_or {ctx : Context} {a b p : Formula}
    (child0 : Level1.Derives ctx (.por p (.por a b)))
    (wf : ((.por p (.por b a)) : Formula).wellFormed ctx.hasArity = true) :
    Level1.Derives ctx (.por p (.por b a)) := by
  let env : Nat → Formula := fun
    | 0 => a
    | 1 => b
    | 4 => p
    | _ => a
  apply Level2.derives_of_shape Level2.shape_disjoined_commute_or env wf
  · simp [env]
  · intro f mem
    simp [Level2.Pattern.substitute, env] at mem
    subst f; exact child0

theorem disjoined_left_expansion {ctx : Context} {a b p : Formula}
    (child0 : Level1.Derives ctx (.por p a))
    (wf : ((.por p (.por b a)) : Formula).wellFormed ctx.hasArity = true)    (suppliedB : b.wellFormed ctx.hasArity = true) :
    Level1.Derives ctx (.por p (.por b a)) := by
  let env : Nat → Formula := fun
    | 0 => a
    | 1 => b
    | 4 => p
    | _ => a
  apply Level2.derives_of_shape Level2.shape_disjoined_left_expansion env wf
  · simp [env, suppliedB]
  · intro f mem
    simp [Level2.Pattern.substitute, env] at mem
    subst f; exact child0

theorem disjoined_modus_ponens {ctx : Context} {a b p : Formula}
    (child0 : Level1.Derives ctx (.por p a)) (child1 : Level1.Derives ctx (.por p (.por (.pnot a) b)))
    (wf : ((.por p b) : Formula).wellFormed ctx.hasArity = true) :
    Level1.Derives ctx (.por p b) := by
  let env : Nat → Formula := fun
    | 0 => a
    | 1 => b
    | 4 => p
    | _ => a
  apply Level2.derives_of_shape Level2.shape_disjoined_modus_ponens env wf
  · simp [env]
  · intro f mem
    simp [Level2.Pattern.substitute, env] at mem
    rcases mem with rfl | rfl <;> assumption

theorem disjoined_modus_ponens_2 {ctx : Context} {a b p : Formula}
    (child0 : Level1.Derives ctx (.por p (.pnot a))) (child1 : Level1.Derives ctx (.por p (.por a b)))
    (wf : ((.por p b) : Formula).wellFormed ctx.hasArity = true) :
    Level1.Derives ctx (.por p b) := by
  let env : Nat → Formula := fun
    | 0 => a
    | 1 => b
    | 4 => p
    | _ => a
  apply Level2.derives_of_shape Level2.shape_disjoined_modus_ponens_2 env wf
  · simp [env]
  · intro f mem
    simp [Level2.Pattern.substitute, env] at mem
    rcases mem with rfl | rfl <;> assumption

theorem disjoined_right_associativity {ctx : Context} {a b c p : Formula}
    (child0 : Level1.Derives ctx (.por p (.por (.por a b) c)))
    (wf : ((.por p (.por a (.por b c))) : Formula).wellFormed ctx.hasArity = true) :
    Level1.Derives ctx (.por p (.por a (.por b c))) := by
  let env : Nat → Formula := fun
    | 0 => a
    | 1 => b
    | 2 => c
    | 4 => p
    | _ => a
  apply Level2.derives_of_shape Level2.shape_disjoined_right_associativity env wf
  · simp [env]
  · intro f mem
    simp [Level2.Pattern.substitute, env] at mem
    subst f; exact child0

theorem disjoined_right_expansion {ctx : Context} {a b p : Formula}
    (child0 : Level1.Derives ctx (.por p a))
    (wf : ((.por p (.por a b)) : Formula).wellFormed ctx.hasArity = true)    (suppliedB : b.wellFormed ctx.hasArity = true) :
    Level1.Derives ctx (.por p (.por a b)) := by
  let env : Nat → Formula := fun
    | 0 => a
    | 1 => b
    | 4 => p
    | _ => a
  apply Level2.derives_of_shape Level2.shape_disjoined_right_expansion env wf
  · simp [env, suppliedB]
  · intro f mem
    simp [Level2.Pattern.substitute, env] at mem
    subst f; exact child0

theorem merge_implications {ctx : Context} {a b c : Formula}
    (child0 : Level1.Derives ctx (.por (.pnot a) c)) (child1 : Level1.Derives ctx (.por (.pnot b) c))
    (wf : ((.por (.pnot (.por a b)) c) : Formula).wellFormed ctx.hasArity = true) :
    Level1.Derives ctx (.por (.pnot (.por a b)) c) := by
  let env : Nat → Formula := fun
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => a
  apply Level2.derives_of_shape Level2.shape_merge_implications env wf
  · simp [env]
  · intro f mem
    simp [Level2.Pattern.substitute, env] at mem
    rcases mem with rfl | rfl <;> assumption

theorem modus_ponens {ctx : Context} {a b : Formula}
    (child0 : Level1.Derives ctx a) (child1 : Level1.Derives ctx (.por (.pnot a) b))
    (wf : (b : Formula).wellFormed ctx.hasArity = true) :
    Level1.Derives ctx b := by
  let env : Nat → Formula := fun
    | 0 => a
    | 1 => b
    | _ => a
  apply Level2.derives_of_shape Level2.shape_modus_ponens env wf
  · simp [env]
  · intro f mem
    simp [Level2.Pattern.substitute, env] at mem
    rcases mem with rfl | rfl <;> assumption

theorem modus_ponens_2 {ctx : Context} {a b : Formula}
    (child0 : Level1.Derives ctx (.pnot a)) (child1 : Level1.Derives ctx (.por a b))
    (wf : (b : Formula).wellFormed ctx.hasArity = true) :
    Level1.Derives ctx b := by
  let env : Nat → Formula := fun
    | 0 => a
    | 1 => b
    | _ => a
  apply Level2.derives_of_shape Level2.shape_modus_ponens_2 env wf
  · simp [env]
  · intro f mem
    simp [Level2.Pattern.substitute, env] at mem
    rcases mem with rfl | rfl <;> assumption

end Silmaril.Milawa.Level3.Proofs
