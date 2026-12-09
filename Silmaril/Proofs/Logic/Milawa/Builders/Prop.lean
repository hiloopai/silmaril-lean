module

public import Silmaril.Logic.Milawa.Builders.Defs
import Silmaril.Logic.Milawa.Level1.Thms

public section

namespace Silmaril.Milawa.Builders.Proofs

open Level1

variable {ctx : Context} {a b c p : Formula}

local prefix:75 "∼" => Formula.pnot
local infixr:55 " ⋎ " => Formula.por

theorem wfOr (h : FormulaOK ctx (a ⋎ b)) : FormulaOK ctx a ∧ FormulaOK ctx b :=
  Bool.and_eq_true_iff.mp h

mutual
  private theorem wfTermMono (t : Term) {arity arity' : String → Nat → Bool}
      {scope : String → Bool} (h : t.wellFormed arity scope = true)
      (le : ∀ f n, arity f n = true → arity' f n = true) :
      t.wellFormed arity' scope = true := by
    cases t with
    | var | quote => exact h
    | call name args =>
      simp only [Term.wellFormed, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, le _ _ h.1.2⟩, wfArgsMono args h.2 le⟩
    | lambda formals body actuals =>
      simp only [Term.wellFormed, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, wfTermMono body h.1.2 le⟩, wfArgsMono actuals h.2 le⟩

  private theorem wfArgsMono (args : Arguments) {arity arity' : String → Nat → Bool}
      {scope : String → Bool} (h : args.wellFormed arity scope = true)
      (le : ∀ f n, arity f n = true → arity' f n = true) :
      args.wellFormed arity' scope = true := by
    cases args with
    | nil => rfl
    | cons a rest =>
      simp only [Arguments.wellFormed, Bool.and_eq_true] at h ⊢
      exact ⟨wfTermMono a h.1 le, wfArgsMono rest h.2 le⟩
end

theorem wfFormulaMono (f : Formula) {arity arity' : String → Nat → Bool}
    (h : f.wellFormed arity = true) (le : ∀ name count, arity name count = true →
      arity' name count = true) : f.wellFormed arity' = true := by
  induction f with
  | pequal l r =>
    have h' := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨wfTermMono l h'.1 le, wfTermMono r h'.2 le⟩
  | pnot a ih => exact ih h
  | por a b ihA ihB =>
    have h' := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ihA h'.1, ihB h'.2⟩

private theorem wfSubstLength (args : Arguments) (sigma : Substitution) :
    (args.substitute sigma).length = args.length := by
  induction args using Arguments.rec (motive_1 := fun _ => True) with
  | var | quote | call | lambda => trivial
  | nil => rfl
  | cons _ _ _ ih => simp only [Arguments.substitute, Arguments.length, ih]

mutual
  private theorem wfSubstTerm {arity : String → Nat → Bool} (sigma : Substitution) (t : Term)
      (h : t.wellFormed arity (fun _ => true) = true)
      (bindings : ∀ name val, sigma.lookup name = some val →
        val.wellFormed arity (fun _ => true) = true) :
      (t.substitute sigma).wellFormed arity (fun _ => true) = true := by
    cases t with
    | var name =>
      simp only [Term.substitute]
      cases eq : sigma.lookup name with
      | none => exact h
      | some val => exact bindings name val eq
    | quote _ => exact h
    | call name args =>
      simp only [Term.substitute, Term.wellFormed, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, by simpa only [wfSubstLength args sigma] using h.1.2⟩,
        wfSubstArgs sigma args h.2 bindings⟩
    | lambda names body args =>
      simp only [Term.substitute, Term.wellFormed, Bool.and_eq_true, wfSubstLength] at h ⊢
      exact ⟨h.1, wfSubstArgs sigma args h.2 bindings⟩

  private theorem wfSubstArgs {arity : String → Nat → Bool} (sigma : Substitution)
      (args : Arguments) (h : args.wellFormed arity (fun _ => true) = true)
      (bindings : ∀ name val, sigma.lookup name = some val →
        val.wellFormed arity (fun _ => true) = true) :
      (args.substitute sigma).wellFormed arity (fun _ => true) = true := by
    cases args with
    | nil => rfl
    | cons a rest =>
      simp only [Arguments.substitute, Arguments.wellFormed, Bool.and_eq_true] at h ⊢
      exact ⟨wfSubstTerm sigma a h.1 bindings, wfSubstArgs sigma rest h.2 bindings⟩
end

theorem wfSubstFormula {f : Formula} (sigma : Substitution) (h : FormulaOK ctx f)
    (bindings : ∀ name val, sigma.lookup name = some val → TermOK ctx val) :
    FormulaOK ctx (f.substitute sigma) := by
  induction f with
  | pequal l r =>
    have h' := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr
      ⟨wfSubstTerm sigma l h'.1 bindings, wfSubstTerm sigma r h'.2 bindings⟩
  | pnot a ih => exact ih h
  | por a b ihA ihB =>
    exact Bool.and_eq_true_iff.mpr ⟨ihA (wfOr h).1, ihB (wfOr h).2⟩

theorem syntaxTerm {t : Term} (h : TermOK ctx t) : t.syntaxOk = true :=
  wfTermMono t h (by simp)

theorem syntaxFormula {f : Formula} (h : FormulaOK ctx f) : f.syntaxOk = true := by
  induction f with
  | pequal l r =>
    have halves : TermOK ctx l ∧ TermOK ctx r := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨syntaxTerm halves.1, syntaxTerm halves.2⟩
  | pnot a ih => exact ih h
  | por a b ihA ihB =>
    exact Bool.and_eq_true_iff.mpr ⟨ihA (wfOr h).1, ihB (wfOr h).2⟩

theorem schema (h : FormulaOK ctx a) : Derives ctx (∼a ⋎ a) := by
  have ok : FormulaOK ctx (∼a ⋎ a) := Bool.and_eq_true_iff.mpr ⟨h, h⟩
  apply Derives.step (method := .propositionalSchema) (extras := .none) (premises := [])
  · simp [step, syntaxFormula ok, h]
  · simp

theorem expand (h : FormulaOK ctx a) (d : Derives ctx b) : Derives ctx (a ⋎ b) := by
  have ok : FormulaOK ctx (a ⋎ b) := Bool.and_eq_true_iff.mpr ⟨h, derives_wellFormed d⟩
  apply Derives.step (method := .expansion) (extras := .none) (premises := [b])
  · simp [step, syntaxFormula ok, h]
  · simpa using d

theorem contract (d : Derives ctx (a ⋎ a)) : Derives ctx a := by
  apply Derives.step (method := .contraction) (extras := .none) (premises := [a ⋎ a])
  · simp [step, syntaxFormula (wfOr (derives_wellFormed d)).1]
  · simpa using d

theorem associate (d : Derives ctx (a ⋎ b ⋎ c)) : Derives ctx ((a ⋎ b) ⋎ c) := by
  obtain ⟨ha, rest⟩ := wfOr (derives_wellFormed d)
  obtain ⟨hb, hc⟩ := wfOr rest
  have ok : FormulaOK ctx ((a ⋎ b) ⋎ c) := Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨ha, hb⟩, hc⟩
  apply Derives.step (method := .associativity) (extras := .none) (premises := [a ⋎ b ⋎ c])
  · simp [step, syntaxFormula ok]
  · simpa using d

theorem cut (d : Derives ctx (a ⋎ b)) (e : Derives ctx (∼a ⋎ c)) : Derives ctx (b ⋎ c) := by
  have ok : FormulaOK ctx (b ⋎ c) := Bool.and_eq_true_iff.mpr
    ⟨(wfOr (derives_wellFormed d)).2, (wfOr (derives_wellFormed e)).2⟩
  apply Derives.step (method := .cut) (extras := .none) (premises := [a ⋎ b, ∼a ⋎ c])
  · simp [step, syntaxFormula ok]
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact d
    · exact e

theorem commute (d : Derives ctx (a ⋎ b)) : Derives ctx (b ⋎ a) :=
  cut d (schema (wfOr (derives_wellFormed d)).1)

theorem associateRight (d : Derives ctx ((a ⋎ b) ⋎ c)) : Derives ctx (a ⋎ b ⋎ c) :=
  commute (associate (commute (associate (commute d))))

theorem rotate (d : Derives ctx (a ⋎ b ⋎ c)) : Derives ctx (b ⋎ c ⋎ a) :=
  associateRight (commute d)

theorem rightExpand (d : Derives ctx a) (h : FormulaOK ctx b) : Derives ctx (a ⋎ b) :=
  commute (expand h d)

theorem mp (d : Derives ctx a) (e : Derives ctx (∼a ⋎ b)) : Derives ctx b :=
  contract (cut (rightExpand d (wfOr (derives_wellFormed e)).2) e)

private theorem contractUnder (d : Derives ctx (a ⋎ b ⋎ b)) : Derives ctx (a ⋎ b) := by
  have h : FormulaOK ctx a := (wfOr (derives_wellFormed d)).1
  exact contract (associate (expand h (commute (associate d))))

theorem contextualMP (d : Derives ctx (p ⋎ a))
    (e : Derives ctx (p ⋎ ∼a ⋎ b)) : Derives ctx (p ⋎ b) :=
  commute (contractUnder (rotate (cut (commute d) (rotate e))))

theorem contextualMPNeg (d : Derives ctx (p ⋎ ∼a))
    (e : Derives ctx (p ⋎ a ⋎ b)) : Derives ctx (p ⋎ b) :=
  commute (contractUnder (rotate (commute (cut (rotate e) (commute d)))))

/-- Insert a disjunct after the leading disjunct. -/
theorem expandMiddle (d : Derives ctx (a ⋎ c)) (h : FormulaOK ctx b) :
    Derives ctx (a ⋎ b ⋎ c) :=
  rotate (rotate (expand h (commute d)))

theorem axiomEntry {f : Formula} (wf : FormulaOK ctx f) (h : f ∈ ctx.axioms) :
    Derives ctx f := by
  apply Derives.step (method := .axiom) (extras := .none) (premises := [])
  · simp [step, syntaxFormula wf, wf, h]
  · simp

theorem theoremEntry {f : Formula} (wf : FormulaOK ctx f) (h : f ∈ ctx.theorems) :
    Derives ctx f := by
  apply Derives.step (method := .theorem) (extras := .none) (premises := [])
  · simp [step, syntaxFormula wf, wf, h]
  · simp

theorem instantiate {f : Formula} (sigma : Substitution) (d : Derives ctx f)
    (ok : substitutionOk sigma = true) (wf : FormulaOK ctx (f.substitute sigma)) :
    Derives ctx (f.substitute sigma) := by
  apply Derives.step (method := .instantiation) (extras := .substitution sigma) (premises := [f])
  · simp [step, syntaxFormula wf, wf, ok]
  · simpa using d

theorem wellFormedOfLeaves (tree : Disjunction)
    (wf : ∀ f ∈ tree.leaves, FormulaOK ctx f) : FormulaOK ctx tree.formula := by
  induction tree with
  | leaf f => exact wf f List.mem_cons_self
  | join l r ihL ihR =>
    exact Bool.and_eq_true_iff.mpr
      ⟨ihL (fun f hf => wf f (List.mem_append_left _ hf)),
        ihR (fun f hf => wf f (List.mem_append_right _ hf))⟩

theorem implyFromLeaf (tree : Disjunction) (wf : FormulaOK ctx tree.formula)
    {f : Formula} (member : f ∈ tree.leaves) : Derives ctx (∼f ⋎ tree.formula) := by
  induction tree with
  | leaf a =>
    have eq : f = a := by simpa only [Disjunction.leaves, List.mem_singleton] using member
    subst f
    exact schema wf
  | join l r ihL ihR =>
    obtain ⟨hl, hr⟩ := wfOr wf
    rcases List.mem_append.1 member with hm | hm
    · exact associateRight (rightExpand (ihL hl hm) hr)
    · exact expandMiddle (ihR hr hm) hl

private theorem combineImplications (x y target : Formula)
    (wf : FormulaOK ctx (x ⋎ y))
    (left : Derives ctx (∼x ⋎ target)) (right : Derives ctx (∼y ⋎ target)) :
    Derives ctx (∼(x ⋎ y) ⋎ target) := by
  have first := cut (rotate (schema wf)) left
  exact contractUnder (associateRight (cut (associateRight first) right))

theorem implyByLeaves (source : Disjunction) (target : Formula)
    (wf : FormulaOK ctx source.formula)
    (rules : ∀ f ∈ source.leaves, Derives ctx (∼f ⋎ target)) :
    Derives ctx (∼source.formula ⋎ target) := by
  induction source with
  | leaf f => exact rules f List.mem_cons_self
  | join left right ihL ihR =>
    exact combineImplications left.formula right.formula target wf
      (ihL (wfOr wf).1 (fun f hf => rules f (List.mem_append_left _ hf)))
      (ihR (wfOr wf).2 (fun f hf => rules f (List.mem_append_right _ hf)))

private theorem implyFromSubset (source target : Disjunction)
    (wf : FormulaOK ctx source.formula)
    (targetWf : FormulaOK ctx target.formula) (subset : ∀ f ∈ source.leaves, f ∈ target.leaves) :
    Derives ctx (∼source.formula ⋎ target.formula) :=
  implyByLeaves source target.formula wf (fun _ mem => implyFromLeaf target targetWf (subset _ mem))

theorem deriveDisjunction (source target : Disjunction)
    (d : Derives ctx source.formula) (targetWf : FormulaOK ctx target.formula)
    (subset : ∀ f ∈ source.leaves, f ∈ target.leaves) : Derives ctx target.formula :=
  mp d (implyFromSubset source target (derives_wellFormed d) targetWf subset)

theorem deriveDisjunctionOfSubset (source target : Disjunction)
    (d : Derives ctx source.formula)
    (subset : ∀ f ∈ source.leaves, f ∈ target.leaves)
    (additional : ∀ f ∈ target.leaves, FormulaOK ctx f) :
    Derives ctx target.formula :=
  deriveDisjunction source target d (wellFormedOfLeaves target additional) subset

private theorem leafWellFormed (tree : Disjunction) (wf : FormulaOK ctx tree.formula)
    {f : Formula} (member : f ∈ tree.leaves) : FormulaOK ctx f := by
  induction tree with
  | leaf a =>
    have eq : f = a := by simpa only [Disjunction.leaves, List.mem_singleton] using member
    subst f
    exact wf
  | join l r ihL ihR =>
    obtain ⟨hl, hr⟩ := wfOr wf
    exact (List.mem_append.1 member).elim (ihL hl) (ihR hr)

theorem deriveDisjunctionOfSameLeaves (source target : Disjunction) (d : Derives ctx source.formula)
    (same : ∀ f, f ∈ source.leaves ↔ f ∈ target.leaves) : Derives ctx target.formula :=
  deriveDisjunctionOfSubset source target d (fun f => (same f).1)
    (fun f mem => leafWellFormed source (derives_wellFormed d) ((same f).2 mem))

theorem disjunctionOfListFormula (head : Formula) (tail : List Formula) :
    (Disjunction.ofList head tail).formula = Level1.disjoin head tail := by
  induction tail generalizing head with
  | nil => rfl
  | cons next rest ih => simp only [Disjunction.ofList, Disjunction.formula, Level1.disjoin, ih]

theorem disjunctionOfListLeaves (head : Formula) (tail : List Formula) :
    (Disjunction.ofList head tail).leaves = head :: tail := by
  induction tail generalizing head with
  | nil => rfl
  | cons next rest ih =>
    simp only [Disjunction.ofList, Disjunction.leaves, ih, List.cons_append, List.nil_append]

end Silmaril.Milawa.Builders.Proofs
