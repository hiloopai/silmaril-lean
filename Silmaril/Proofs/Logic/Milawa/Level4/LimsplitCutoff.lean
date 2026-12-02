module

public import Silmaril.Logic.Milawa.Level4.LimsplitCutoff.Defs
import Silmaril.Logic.Milawa.Level1.Thms

public section

namespace Silmaril.Milawa.Level4.LimsplitCutoff.Proofs

open Level1 (Appeal disjoin)
open Formula (por pnot)

theorem sourceOk_iff (input : Input) : sourceOk input = true ↔ SourceGuard input := by
  cases input with
  | mk method claim premises extras =>
    cases extras <;> cases premises with
    | nil => simp [sourceOk, SourceGuard]
    | cons child rest =>
      cases rest <;> simp [sourceOk, SourceGuard, List.all_eq_true, Bool.and_eq_true,
        Bool.or_eq_true, and_assoc]

private structure Checked (ctx : Context) (f : Formula) where
  appeal : Appeal
  checked : appeal.checkTree ctx = true
  claim : appeal.claim = f

variable {ctx : Context} {a b c p : Formula}

private theorem Checked.syntaxOk {f : Formula} (pf : Checked ctx f) : f.syntaxOk = true := by
  obtain ⟨⟨method, claim, children, extras⟩, checked, rfl⟩ := pf
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1

private theorem Checked.wellFormed {f : Formula} (pf : Checked ctx f) :
    f.wellFormed ctx.hasArity = true :=
  Level1.derives_wellFormed (Level1.level_contract (Level1.accepts_iff.mpr ⟨pf.checked, pf.claim⟩))

private def commute (pf : Checked ctx (por a b)) : Checked ctx (por b a) := by
  have syn := pf.syntaxOk
  have wf := pf.wellFormed
  simp [Formula.syntaxOk, Formula.wellFormed] at syn
  simp [Formula.wellFormed] at wf
  let schema := Appeal.node .propositionalSchema (por (pnot a) a) [] .none
  have schemaClaim : schema.claim = por (pnot a) a := rfl
  refine ⟨.node .cut (por b a) [pf.appeal, schema] .none, ?_, rfl⟩
  simp only [Appeal.checkTree, List.map_cons, List.map_nil, pf.claim, schemaClaim]
  simp [Appeal.checkTree, Appeal.checkForest, pf.checked, Level1.step,
    Formula.syntaxOk, Formula.wellFormed, syn.1, syn.2, wf.1, schema]

private def assoc (pf : Checked ctx (por a (por b c))) : Checked ctx (por (por a b) c) := by
  have syn := pf.syntaxOk
  simp [Formula.syntaxOk, Formula.wellFormed] at syn
  refine ⟨.node .associativity (por (por a b) c) [pf.appeal] .none, ?_, rfl⟩
  simp [Appeal.checkTree, Appeal.checkForest, pf.claim, pf.checked, Level1.step,
    Formula.syntaxOk, Formula.wellFormed, syn.1, syn.2.1, syn.2.2]

private def expand (a : Formula) (wf : a.wellFormed ctx.hasArity = true)
    (syn : a.syntaxOk = true) (pf : Checked ctx b) : Checked ctx (por a b) := by
  refine ⟨.node .expansion (por a b) [pf.appeal] .none, ?_, rfl⟩
  simpa [Appeal.checkTree, Appeal.checkForest, pf.claim, pf.checked, Level1.step, wf,
    Formula.syntaxOk, Formula.wellFormed] using And.intro syn pf.syntaxOk

private def contract (pf : Checked ctx (por a a)) : Checked ctx a := by
  have syn := pf.syntaxOk
  simp [Formula.syntaxOk, Formula.wellFormed] at syn
  refine ⟨.node .contraction a [pf.appeal] .none, ?_, rfl⟩
  simp [Appeal.checkTree, Appeal.checkForest, pf.claim, pf.checked, Level1.step, Formula.syntaxOk,
    syn]

-- These two compositions follow build/prop.lisp and use the checked input only once.
private def disjoinedContract (pf : Checked ctx (por p (por a a))) : Checked ctx (por p a) := by
  have wf : p.wellFormed ctx.hasArity = true := by
    simpa [Formula.wellFormed] using (Bool.and_eq_true_iff.mp pf.wellFormed).1
  have syn : p.syntaxOk = true := (Bool.and_eq_true_iff.mp pf.syntaxOk).1
  exact contract (assoc (expand p wf syn (commute (assoc pf))))

private def disjoinedCommute (pf : Checked ctx (por p (por a b))) : Checked ctx (por p (por b a)) := by
  have wf : a.wellFormed ctx.hasArity = true ∧ b.wellFormed ctx.hasArity = true :=
    Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pf.wellFormed).2
  have syn : a.syntaxOk = true ∧ b.syntaxOk = true :=
    Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pf.syntaxOk).2
  let first : Checked ctx (por a (por (por b a) p)) :=
    pf |> assoc |> expand a wf.1 syn.1 |> assoc |> commute |> assoc |> assoc |> commute
  exact first |> expand b wf.2 syn.2 |> assoc |> assoc |> commute |> disjoinedContract

private def cutoffStep (pf : Checked ctx (por (por a p) b)) : Checked ctx (por p (por a b)) :=
  disjoinedCommute (commute (assoc (commute pf)))

private def movePrefix (suffix : Formula) (pending : List Formula) (acc : Formula)
    (pf : Checked ctx (por (pending.foldr por suffix) acc)) :
    Checked ctx (por suffix (pending.reverse.foldr por acc)) :=
  match pending with
  | [] => pf
  | a :: rest => by
    simpa [List.reverse_cons, List.foldr_append] using
      movePrefix suffix rest (por a acc) (cutoffStep pf)

private def reverseAux (head : Formula) (tail : List Formula) (acc : Formula)
    (pf : Checked ctx (por (disjoin head tail) acc)) :
    Checked ctx ((head :: tail).reverse.foldr por acc) :=
  match tail with
  | [] => pf
  | next :: rest => by
    simpa [List.reverse_cons, List.foldr_append] using
      reverseAux next rest (por head acc) (cutoffStep pf)

private def disjoinList : List Formula → Option Formula
  | [] => none
  | a :: rest => some (disjoin a rest)

private theorem disjoinList_append_cons (as : List Formula) (b : Formula) (bs : List Formula) :
    disjoinList (as ++ b :: bs) = some (as.foldr por (disjoin b bs)) := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons c cs =>
      change (disjoinList ((c :: cs) ++ b :: bs)).map (por a) = _
      rw [ih]
      rfl

private theorem clauseFormula_eq (ts : List Term) :
    clauseFormula ts = disjoinList (ts.map literal) := by
  cases ts <;> rfl

private def reverseDisjoin (head : Formula) (tail : List Formula) (claim : Formula)
    (h : disjoinList (head :: tail).reverse = some claim)
    (pf : Checked ctx (disjoin head tail)) : Checked ctx claim :=
  match tail with
  | [] => by
    obtain rfl : head = claim := Option.some.inj h
    exact pf
  | next :: rest => by
    have eq : ((next :: rest).reverse.foldr por head) = claim := by
      simpa [List.reverse_cons (as := next :: rest), disjoinList_append_cons, disjoin] using h
    exact eq ▸ reverseAux next rest head (commute pf)

private def cutoff (todo done : List Term) (child claim : Formula)
    (source : clauseFormula (done.reverse ++ todo) = some child)
    (target : splitGoal todo done = some claim)
    (pf : Checked ctx child) : Checked ctx claim := by
  cases todo with
  | nil =>
    cases h : (done.map literal).reverse with
    | nil =>
      rw [List.append_nil, clauseFormula_eq, List.map_reverse, h] at source
      cases source
    | cons a as =>
      have hs : disjoin a as = child := by
        simpa [clauseFormula_eq, List.map_reverse, h, disjoinList] using source
      have hd : disjoinList (a :: as).reverse = some claim := by
        change clauseFormula done = some claim at target
        rw [← h, List.reverse_reverse, ← clauseFormula_eq]
        exact target
      exact reverseDisjoin a as claim hd (hs.symm ▸ pf)
  | cons t ts =>
    let b := literal t
    let bs := ts.map literal
    cases h : (done.map literal).reverse with
    | nil =>
      have hd : done = [] := by simpa using h
      subst done
      have eq : child = claim := by
        simpa [splitGoal, clauseFormula] using source.symm.trans target
      exact eq ▸ pf
    | cons a as =>
      have hs : por a (as.foldr por (disjoin b bs)) = child := by
        rw [clauseFormula_eq, List.map_append, List.map_reverse, h] at source
        change disjoinList ((a :: as) ++ b :: bs) = some child at source
        rw [disjoinList_append_cons] at source
        exact Option.some.inj source
      have hd : clauseFormula done = some (as.reverse.foldr por a) := by
        rw [clauseFormula_eq, ← List.reverse_reverse (done.map literal), h,
          List.reverse_cons, disjoinList_append_cons]
        rfl
      have eq : por (disjoin b bs) (as.reverse.foldr por a) = claim := by
        simpa only [splitGoal, clauseFormula.eq_2, hd, Option.some.injEq] using target
      exact eq ▸ movePrefix (disjoin b bs) as a (commute (hs.symm ▸ pf))

def build {todo done : List Term} {child claim : Formula}
    (source : clauseFormula (done.reverse ++ todo) = some child)
    (target : splitGoal todo done = some claim)
    (pf : {appeal : Appeal // Level1.level.Accepts ctx appeal child}) :
    {appeal : Appeal // Level1.level.Accepts ctx appeal claim} :=
  let checked := Level1.accepts_iff.mp pf.property
  let result := cutoff todo done child claim source target ⟨pf.val, checked.1, checked.2⟩
  ⟨result.appeal, Level1.accepts_iff.mpr ⟨result.checked, result.claim⟩⟩

theorem derives {input : Input} (localOk : sourceOk input = true)
    (premises : ∀ child ∈ input.premises, Level1.Derives ctx child) :
    Level1.Derives ctx input.claim := by
  obtain ⟨e, child, _, children, _, _, _, _, _, target, source⟩ := (sourceOk_iff input).mp localOk
  obtain ⟨appeal, accepted⟩ := Level1.derives_witness (premises child (by simp [children]))
  exact Level1.level_contract (build (todo := e.todo) (done := e.done) source target
    ⟨appeal, accepted⟩).property

end Silmaril.Milawa.Level4.LimsplitCutoff.Proofs
