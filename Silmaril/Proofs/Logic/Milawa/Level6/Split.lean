module

public import Silmaril.Logic.Milawa.Level6.Context.Defs
public import Silmaril.Logic.Milawa.ClauseRules.Frontier.Defs
import Silmaril.Logic.Milawa.Level4.LimsplitCutoff.Thms
import Silmaril.Logic.Milawa.Builders.Thms
import Silmaril.Logic.Milawa.ClauseRules.Frontier.Thms
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level6.Literals
import Silmaril.Proofs.Logic.Milawa.Builders.Prop
import Silmaril.Proofs.Logic.Milawa.Builders.Equality

public section

namespace Silmaril.Milawa.Level6.Proofs

open Builders Builders.Proofs ClauseRules Level1
open Source (n neg)
local infix:64 " ≐ " => Formula.pequal
local infixr:55 " ⋎ " => Formula.por
local prefix:65 "∼" => Formula.pnot

variable {ctx : Context}

private theorem replaceHead {old new : Term} {tail : List Term}
    (law : Derives ctx ((old ≐ n) ⋎ literal new)) (child : ClauseDerives ctx (old :: tail)) :
    ClauseDerives ctx (new :: tail) := by
  obtain ⟨f, hf, d⟩ := child
  cases tail with
  | nil =>
    cases hf
    have w := (wfOr (derives_wellFormed law)).2
    exact ⟨_, rfl, contract (cut law (rightExpand d w))⟩
  | cons a rest =>
    cases hf
    exact ⟨_, rfl, cut law d⟩

private theorem deriveBranch {a b c d out : Term} {tail : List Term}
    (law : Derives ctx (∼(literal a ⋎ literal b) ⋎
      ∼(literal c ⋎ literal d) ⋎ literal out))
    (left : ClauseDerives ctx (a :: b :: tail)) (right : ClauseDerives ctx (c :: d :: tail)) :
    ClauseDerives ctx (out :: tail) := by
  obtain ⟨fl, hl, dl⟩ := left
  obtain ⟨fr, hr, dr⟩ := right
  cases tail with
  | nil =>
    cases hl
    cases hr
    exact ⟨_, rfl, mp dr (mp dl law)⟩
  | cons first rest =>
    cases hl
    cases hr
    let p := Level1.disjoin (literal first) (rest.map literal)
    have lp : Derives ctx (p ⋎ literal a ⋎ literal b) := rotate (rotate dl)
    have rp : Derives ctx (p ⋎ literal c ⋎ literal d) := rotate (rotate dr)
    have wp := (wfOr (derives_wellFormed lp)).1
    exact ⟨_, rfl, commute (contextualMP rp (contextualMP lp (expand wp law)))⟩

private theorem splitLaw (ready : SourceContext ctx) (negative : Bool) {a b c : Term}
    (ha : TermOK ctx a) (hb : TermOK ctx b) (hc : TermOK ctx c) :
    let signed := fun term => literal (if negative then neg term else term)
    Derives ctx (∼(literal (notTerm a) ⋎ signed b) ⋎ ∼(literal a ⋎ signed c) ⋎
      signed (ifTerm a b c)) := by
  cases negative
  · exact theoremXYZ ready (f := Source.auxSplit false) (by decide) ha hb hc
  · exact theoremXYZ ready (f := Source.auxSplit true) (by decide) ha hb hc

private theorem trivialDerives (ready : SourceContext ctx) {a b : Term} {rest done : List Term}
    (wa : TermOK ctx a) (wb : TermOK ctx b) (wr : TermsOK ctx rest) (wd : TermsOK ctx done)
    (h : trivialBranch a b rest done = true) : ClauseDerives ctx ((a :: b :: rest) ++ done) := by
  have all := termsAppend (termsCons wa (termsCons wb wr)) wd
  have first : a ∈ (a :: b :: rest) ++ done := by simp
  have second : b ∈ (a :: b :: rest) ++ done := by simp
  simp only [trivialBranch, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with (((((ho | ho) | eq) | hrest) | hdone) | hrest) | hdone
  · exact fromLiteral (obviousDerives ready ho wa) all first
  · exact fromLiteral (obviousDerives ready ho wb) all second
  · exact fromPair (complementPair ready wa) all first (eq.symm ▸ second)
  · exact fromPair (complementPair ready wa) all first (by simp [hrest])
  · exact fromPair (complementPair ready wa) all first (by simp [hdone])
  · exact fromPair (complementPair ready wb) all second (by simp [hrest])
  · exact fromPair (complementPair ready wb) all second (by simp [hdone])

private theorem stepDerivation (ready : SourceContext ctx) (head : Term) (rest done : List Term)
    (wh : TermOK ctx head) (wr : TermsOK ctx rest) (wd : TermsOK ctx done) :
    match splitStep head rest done with
    | .advance todo nextDone =>
      TermsOK ctx todo ∧ TermsOK ctx nextDone ∧
        (ClauseDerives ctx (todo ++ nextDone) → ClauseDerives ctx ((head :: rest) ++ done))
    | .branch a b c d tail nextDone =>
      TermOK ctx a ∧ TermOK ctx b ∧ TermOK ctx c ∧ TermOK ctx d ∧
        TermsOK ctx tail ∧ TermsOK ctx nextDone ∧
        (ClauseDerives ctx ((a :: b :: tail) ++ nextDone) →
          ClauseDerives ctx ((c :: d :: tail) ++ nextDone) →
          ClauseDerives ctx ((head :: rest) ++ done)) := by
  have originalWf := termsAppend (termsCons wh wr) wd
  cases ng : negativeGuts head with
  | some gut =>
    have wg := wfNegativeGut ng wh
    cases innerNeg : negativeGuts gut with
    | some inner =>
      have wi := wfNegativeGut innerNeg wg
      simp only [splitStep, ng, innerNeg]
      refine ⟨termsCons wi wr, wd, fun child => replaceHead ?_ child⟩
      exact cut (commute (negativePair ready innerNeg wg).1) (negativePair ready ng wh).2
    | none =>
      cases isIf : ifParts gut with
      | none =>
        have wn := wfNot ready.arities wg
        simp only [splitStep, ng, innerNeg, isIf]
        refine ⟨wr, termsCons wn wd, fun child => replaceHead
          (replaceLiteralLaw ready (negativeStandardize ready ng wh)) ?_⟩
        apply clauseSubset child (by simp) (termsCons wn (termsAppend wr wd))
        simp only [List.mem_append, List.mem_cons]
        grind
      | some parts =>
        obtain ⟨a,b,c⟩ := parts
        obtain ⟨wa,wb,wc⟩ := wfIfParts (ifPartsEq isIf ▸ wg)
        simp only [splitStep, ng, innerNeg, isIf]
        refine ⟨wfNot ready.arities wa, wfNot ready.arities wb, wa, wfNot ready.arities wc,
          wr, wd, fun l r => replaceHead ?_ (deriveBranch (splitLaw ready true wa wb wc) l r)⟩
        exact replaceLiteralLaw ready (ifPartsEq isIf ▸ negativeStandardize ready ng wh)
  | none =>
    cases isIf : ifParts head with
    | none =>
      simp only [splitStep, ng, isIf]
      refine ⟨wr, termsCons wh wd, fun child => clauseSubset child (by simp) originalWf ?_⟩
      simp only [List.mem_append, List.mem_cons, List.cons_append]
      grind
    | some parts =>
      obtain ⟨a,b,c⟩ := parts
      have eq := ifPartsEq isIf
      obtain ⟨wa,wb,wc⟩ := wfIfParts (eq ▸ wh)
      simp only [splitStep, ng, isIf]
      exact ⟨wfNot ready.arities wa, wb, wa, wc, wr, wd,
        fun l r => eq.symm ▸ deriveBranch (splitLaw ready false wa wb wc) l r⟩

open Level4.LimsplitCutoff (sourceOk sourceOk_iff splitGoal methodName)

private theorem cutoffTree (todo done : List Term) (more : todo ++ done ≠ []) :
    ∃ tree : Disjunction, splitGoal todo done = some tree.formula ∧
      tree.leaves = (todo ++ done).map literal := by
  cases todo with
  | nil =>
    cases done with
    | nil => exact (more rfl).elim
    | cons d ds =>
      refine ⟨Disjunction.ofList (literal d) (ds.map literal), ?_, ?_⟩
      · rw [Disjunction.ofList_formula]
        rfl
      · exact Disjunction.ofList_leaves _ _
  | cons a as =>
    cases done with
    | nil =>
      refine ⟨Disjunction.ofList (literal a) (as.map literal), ?_, ?_⟩
      · rw [Disjunction.ofList_formula]
        rfl
      · rw [List.append_nil]
        exact Disjunction.ofList_leaves _ _
    | cons d ds =>
      refine ⟨.join (Disjunction.ofList (literal a) (as.map literal))
        (Disjunction.ofList (literal d) (ds.map literal)), ?_, ?_⟩
      · simp only [Disjunction.formula, Disjunction.ofList_formula]
        rfl
      · simp only [Disjunction.leaves, Disjunction.ofList_leaves, List.map_append,
          List.map_cons]

private theorem cutoffDerives {todo done : List Term} (wt : TermsOK ctx todo)
    (wd : TermsOK ctx done) (d : ClauseDerives ctx (done.reverse ++ todo)) :
    ClauseDerives ctx (todo ++ done) := by
  obtain ⟨premise, ep, checked⟩ := d
  have nonempty : todo ≠ [] ∨ done ≠ [] := by
    cases todo <;> cases done <;> first | contradiction | simp
  have more : todo ++ done ≠ [] := by
    intro empty
    obtain ⟨h,t⟩ := List.append_eq_nil_iff.1 empty
    exact nonempty.elim (fun ne => ne h) (fun ne => ne t)
  obtain ⟨tree, shape, leaves⟩ := cutoffTree todo done more
  let step : Level4.LimsplitCutoff.Input := ⟨methodName, tree.formula,
    [premise], some ⟨todo, done, true⟩⟩
  have localOk : sourceOk step = true := (sourceOk_iff _).2
    ⟨_, _, rfl, rfl, rfl, rfl, fun t m => syntaxTerm (wt t m),
      fun t m => syntaxTerm (wd t m), nonempty, shape, ep⟩
  have proof := Level4.LimsplitCutoff.derives localOk
    (fun f m => (List.mem_singleton.1 m).symm ▸ checked)
  exact fromTree proof more (termsAppend wt wd) (by rw [leaves]; exact fun _ h => h)

theorem splitFrontierDerivation (ready : SourceContext ctx) (limit : Option Nat)
    (todo done : List Term) (wt : TermsOK ctx todo) (wd : TermsOK ctx done) :
    (∀ clause ∈ splitFrontier limit todo done, TermsOK ctx clause) ∧
    ((∀ clause ∈ splitFrontier limit todo done, ClauseDerives ctx clause) →
      ClauseDerives ctx (todo ++ done)) := by
  generalize index : todoWeight todo = weight
  induction weight using Nat.strongRecOn generalizing limit todo done with
  | ind weight ih =>
    rw [splitFrontier.eq_def]
    split
    · refine ⟨?_, fun premises => cutoffDerives wt wd (premises _ List.mem_cons_self)⟩
      intro clause member
      rw [List.mem_singleton.1 member]
      exact termsAppend (fun _ h => wd _ (List.mem_reverse.1 h)) wt
    · cases todo with
      | nil => simpa using And.intro wd (fun d : ClauseDerives ctx done => d)
      | cons head rest =>
        have support := stepDerivation ready head rest done (wt _ List.mem_cons_self)
          (fun t m => wt t (List.mem_cons_of_mem _ m)) wd
        have smaller := splitStep_decreases head rest done
        simp only []
        split
        next newTodo newDone eq =>
          rw [eq] at support smaller
          obtain ⟨wf, derive⟩ :=
            ih _ (index ▸ smaller) limit newTodo newDone support.1 support.2.1 rfl
          exact ⟨wf, fun d => support.2.2 (derive d)⟩
        next a b c d rest' done' eq =>
          rw [eq] at support smaller
          obtain ⟨wa, wb, wc, wD, wRest, wDone, combine⟩ := support
          have wLeft := termsCons wa (termsCons wb wRest)
          have wRight := termsCons wc (termsCons wD wRest)
          split
          next h₁ h₂ =>
            exact ⟨by simp, fun _ => combine (trivialDerives ready wa wb wRest wDone h₁)
              (trivialDerives ready wc wD wRest wDone h₂)⟩
          next h₁ _ =>
            obtain ⟨wf, derive⟩ := ih _ (index ▸ smaller.2) limit (c :: d :: rest')
              done' wRight wDone rfl
            exact ⟨wf, fun proofs => combine (trivialDerives ready wa wb wRest wDone h₁)
              (derive proofs)⟩
          next _ h₂ =>
            obtain ⟨wf, derive⟩ := ih _ (index ▸ smaller.1) limit (a :: b :: rest')
              done' wLeft wDone rfl
            exact ⟨wf, fun proofs => combine (derive proofs)
              (trivialDerives ready wc wD wRest wDone h₂)⟩
          next =>
            let budget := limit.map Nat.pred
            obtain ⟨leftWf, leftDerives⟩ := ih _ (index ▸ smaller.1) budget (a :: b :: rest')
              done' wLeft wDone rfl
            obtain ⟨rightWf, rightDerives⟩ := ih _ (index ▸ smaller.2) budget (c :: d :: rest')
              done' wRight wDone rfl
            refine ⟨?_, fun proofs => combine
              (leftDerives (fun clause m => proofs clause (List.mem_append_left _ (List.mem_reverse.2 m))))
              (rightDerives (fun clause m => proofs clause (List.mem_append_right _ m)))⟩
            intro clause m
            exact (List.mem_append.1 m).elim (fun h => leftWf clause (List.mem_reverse.1 h))
              (rightWf clause)

theorem checkedFrontier {clauses : List (List Term)} {premises : List Formula}
    (eq : frontierFormulas clauses = some premises)
    (d : ∀ f ∈ premises, Derives ctx f) : ∀ c ∈ clauses, ClauseDerives ctx c := by
  induction clauses generalizing premises with
  | nil => simp
  | cons c rest ih =>
    rw [frontierFormulas, List.mapM_cons] at eq
    change (clauseFormula c).bind
      (fun f => (frontierFormulas rest).bind fun fs => some (f :: fs)) = some premises at eq
    obtain ⟨f, hf, remaining⟩ := Option.bind_eq_some_iff.1 eq
    obtain ⟨fs, hfs, eliminated⟩ := Option.bind_eq_some_iff.1 remaining
    cases eliminated
    intro clause member
    rcases List.mem_cons.1 member with rfl | hm
    · exact ⟨f, hf, d f List.mem_cons_self⟩
    · exact ih hfs (fun f hm => d f (List.mem_cons_of_mem _ hm)) clause hm

private theorem guardDerives (ready : SourceContext ctx) {clause : List Term} {limit : Option Nat}
    {claim : Formula} {children : List Formula}
    (ok : splitGuard ctx claim children clause (splitFrontier limit clause []) = true)
    (premises : ∀ f ∈ children, Derives ctx f) : Derives ctx claim := by
  simp only [splitGuard, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨terms, target⟩, frontier⟩ := ok
  obtain ⟨out, eq, d⟩ := (splitFrontierDerivation ready limit clause []
    (List.all_eq_true.1 terms) (by intro _ h; contradiction)).2 (checkedFrontier frontier premises)
  rw [List.append_nil, target] at eq
  exact (Option.some.inj eq).symm ▸ d

theorem simpleSplitDerives (ready : SourceContext ctx) {method : String}
    {claim : Formula} {children : List Formula} {extras : Option (List Term)}
    (accepted : simpleSplitCheck ctx method claim children extras = true)
    (premises : ∀ f ∈ children, Derives ctx f) : Derives ctx claim := by
  cases extras with
  | none => simp [simpleSplitCheck] at accepted
  | some c => exact guardDerives ready (Bool.and_eq_true_iff.mp accepted).2 premises

theorem simpleLimsplitDerives (ready : SourceContext ctx) {method : String}
    {claim : Formula} {children : List Formula} {extras : Option LimitedExtras}
    (accepted : simpleLimsplitCheck ctx method claim children extras = true)
    (premises : ∀ f ∈ children, Derives ctx f) : Derives ctx claim := by
  cases extras with
  | none => simp [simpleLimsplitCheck] at accepted
  | some e => exact guardDerives ready (Bool.and_eq_true_iff.mp accepted).2 premises

end Silmaril.Milawa.Level6.Proofs
