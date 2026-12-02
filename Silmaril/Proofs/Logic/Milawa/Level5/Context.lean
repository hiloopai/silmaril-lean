module

public import Silmaril.Logic.Milawa.Level5.Context.Defs
import Silmaril.Proofs.Logic.Milawa.Level5.Propositional
import Silmaril.Logic.Milawa.Level1.Thms

public section

namespace Silmaril.Milawa.Level5.Proofs

open Formula (por pnot pequal)
open Level1 (Derives)

mutual
  theorem termMono {arity arity' : String → Nat → Bool} {scope scope' : String → Bool}
      (t : Term) (ha : ∀ n k, arity n k = true → arity' n k = true)
      (hs : ∀ n, scope n = true → scope' n = true)
      (h : t.wellFormed arity scope = true) : t.wellFormed arity' scope' = true := by
    cases t with
    | var n =>
      simp only [Term.wellFormed, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hs n h.2⟩
    | quote _ => rfl
    | call f args =>
      simp only [Term.wellFormed, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, ha f args.length h.1.2⟩, argsMono args ha hs h.2⟩
    | lambda formals body actuals =>
      simp only [Term.wellFormed, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, termMono body ha (fun _ h => h) h.1.2⟩, argsMono actuals ha hs h.2⟩

  theorem argsMono {arity arity' : String → Nat → Bool} {scope scope' : String → Bool}
      (args : Arguments) (ha : ∀ n k, arity n k = true → arity' n k = true)
      (hs : ∀ n, scope n = true → scope' n = true)
      (h : args.wellFormed arity scope = true) : args.wellFormed arity' scope' = true := by
    cases args with
    | nil => rfl
    | cons t rest =>
      simp only [Arguments.wellFormed, Bool.and_eq_true] at h ⊢
      exact ⟨termMono t ha hs h.1, argsMono rest ha hs h.2⟩
end

theorem formulaMono {arity arity' : String → Nat → Bool} (f : Formula)
    (ha : ∀ n k, arity n k = true → arity' n k = true)
    (h : f.wellFormed arity = true) : f.wellFormed arity' = true := by
  induction f with
  | pequal a b =>
    simp only [Formula.wellFormed, Bool.and_eq_true] at h ⊢
    exact ⟨termMono a ha (fun _ h => h) h.1, termMono b ha (fun _ h => h) h.2⟩
  | pnot f ih => exact ih h
  | por a b ia ib =>
    simp only [Formula.wellFormed, Bool.and_eq_true] at h ⊢
    exact ⟨ia h.1, ib h.2⟩

variable {ctx : Context}

theorem termSyntax {t : Term} (h : TermOk ctx t) : t.syntaxOk = true :=
  termMono t (fun _ _ _ => rfl) (fun _ h => h) h

theorem formulaSyntax {f : Formula} (h : f.wellFormed ctx.hasArity = true) : f.syntaxOk = true :=
  formulaMono f (fun _ _ _ => rfl) h

theorem admitted (h : checkContext ctx = true) : SourceContext ctx := by
  simp only [checkContext, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private def requiredContext : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3)]

private theorem allowed (h : SourceContext ctx) (n : String) (k : Nat)
    (ok : requiredContext.hasArity n k = true) : ctx.hasArity n k = true := by
  simp only [requiredContext, Context.hasArity, List.lookup, beq_iff_eq] at ok
  split at ok
  · rename_i heq
    simp only [beq_iff_eq] at heq
    simp only [Option.some.injEq] at ok
    subst n; subst k
    exact h.notArity
  · split at ok
    · rename_i heq
      simp only [beq_iff_eq] at heq
      simp only [Option.some.injEq] at ok
      subst n; subst k
      exact h.equalArity
    · split at ok
      · rename_i heq
        simp only [beq_iff_eq] at heq
        simp only [Option.some.injEq] at ok
        subst n; subst k
        exact h.iffArity
      · split at ok
        · rename_i heq
          simp only [beq_iff_eq] at heq
          simp only [Option.some.injEq] at ok
          subst n; subst k
          exact h.ifArity
        · cases ok

private theorem requiredWellFormed (f : Formula) (h : f ∈ Source.axioms ++ Source.theorems) :
    f.wellFormed requiredContext.hasArity = true := by
  have all : (Source.axioms ++ Source.theorems).all
      (fun f => f.wellFormed requiredContext.hasArity) = true := by decide
  exact List.all_eq_true.mp all f h

theorem sourceAxiom (h : SourceContext ctx) {f : Formula} (mem : f ∈ Source.axioms) :
    Derives ctx f := by
  have wf := formulaMono f (allowed h) (requiredWellFormed f (List.mem_append_left _ mem))
  exact axiomMember wf (formulaSyntax wf) (h.axioms f mem)

theorem sourceTheorem (h : SourceContext ctx) {f : Formula} (mem : f ∈ Source.theorems) :
    Derives ctx f := by
  have wf := formulaMono f (allowed h) (requiredWellFormed f (List.mem_append_right _ mem))
  exact theoremMember wf (formulaSyntax wf) (h.theorems f mem)

theorem instanceOf {f : Formula} (pf : Derives ctx f) (σ : Substitution)
    (wf : (f.substitute σ).wellFormed ctx.hasArity = true) (ok : substitutionOk σ = true) :
    Derives ctx (f.substitute σ) :=
  instantiate σ ok pf wf (formulaSyntax wf)

theorem eqRefl (h : SourceContext ctx) {t : Term} (ht : TermOk ctx t) : Derives ctx (pequal t t) := by
  have pf := sourceAxiom h (f := Source.axiomReflexivity) (by decide)
  exact instanceOf pf [("X", t)] (by change (pequal t t).wellFormed ctx.hasArity = true; simpa [Formula.wellFormed] using ht)
    (by simp [substitutionOk, variableName, termSyntax ht])

theorem eqSym (h : SourceContext ctx) (p : Option Formula) {a b : Term}
    (ha : TermOk ctx a) (hb : TermOk ctx b) (pf : Derives ctx (withDisjunct p (pequal a b))) :
    Derives ctx (withDisjunct p (pequal b a)) := by
  have template := sourceTheorem h (f := Source.theoremCommutativityOfPequal) (by decide)
  have inst := instanceOf template [("X", a), ("Y", b)]
    (by simp [Source.theoremCommutativityOfPequal, Formula.substitute, Term.substitute, List.lookup,
      Formula.wellFormed, ha, hb])
    (by simp [substitutionOk, variableName, termSyntax ha, termSyntax hb])
  have rule : Derives ctx (por (pnot (pequal a b)) (pequal b a)) := inst
  cases p with
  | none => exact modusPonens pf rule
  | some _ => exact disjoinedMP pf rule

theorem eqTrans (h : SourceContext ctx) (p : Option Formula) {a b c : Term}
    (ha : TermOk ctx a) (hb : TermOk ctx b) (hc : TermOk ctx c)
    (ab : Derives ctx (withDisjunct p (pequal a b)))
    (bc : Derives ctx (withDisjunct p (pequal b c))) :
    Derives ctx (withDisjunct p (pequal a c)) := by
  have template := sourceTheorem h (f := Source.theoremTransitivityOfPequal) (by decide)
  have rule : Derives ctx (por (pnot (pequal a b)) (por (pnot (pequal b c)) (pequal a c))) :=
    instanceOf template [("X", a), ("Y", b), ("Z", c)]
      (by simp [Source.theoremTransitivityOfPequal, Formula.substitute, Term.substitute, List.lookup,
        Formula.wellFormed, ha, hb, hc])
      (by simp [substitutionOk, variableName, termSyntax ha, termSyntax hb, termSyntax hc])
  cases p with
  | none => exact modusPonens bc (modusPonens ab rule)
  | some p => exact disjoinedCut bc (disjoinedMP ab rule)

theorem stripWellFormed {p : Option Formula} {f : Formula}
    (pf : Derives ctx (withDisjunct p f)) : f.wellFormed ctx.hasArity = true :=
  match p with
  | none => Level1.derives_wellFormed pf
  | some _ => (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed pf)).2

theorem addDisjunct {p : Option Formula} {a b : Formula}
    (pfa : Derives ctx (withDisjunct p a)) (pfb : Derives ctx b) :
    Derives ctx (withDisjunct p b) :=
  match p with
  | none => pfb
  | some _ => expand (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed pfa)).1
      (Bool.and_eq_true_iff.mp (syntaxOk pfa)).1 pfb

theorem replaceLiteral (h : SourceContext ctx) (p : Option Formula) {a b : Term}
    (eq : Derives ctx (withDisjunct p (pequal a b)))
    (lit : Derives ctx (withDisjunct p (literal b))) :
    Derives ctx (withDisjunct p (literal a)) := by
  have ⟨wa, wb⟩ := Bool.and_eq_true_iff.mp (stripWellFormed eq)
  have template := sourceTheorem h (f := Source.theoremSubstituteIntoNotPequal) (by decide)
  have rule : Derives ctx (por (pequal b nil) (por (pnot (pequal a b)) (literal a))) :=
    instanceOf template [("X", b), ("Y", nil), ("Z", a)]
      (by change (por (pequal b nil) (por (pnot (pequal a b)) (literal a))).wellFormed _ = true
          simp [Formula.wellFormed, literal, nil, Term.wellFormed, wa, wb])
      (by simp [substitutionOk, variableName, show nil.syntaxOk = true from rfl,
          termSyntax wa, termSyntax wb])
  exact usePremise p eq (useNegativePremise p lit (addDisjunct eq rule))

end Silmaril.Milawa.Level5.Proofs
