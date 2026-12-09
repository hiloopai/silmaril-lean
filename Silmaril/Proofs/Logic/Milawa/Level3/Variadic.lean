module

public import Silmaril.Logic.Milawa.Level3.Variadic.Defs
import Silmaril.Proofs.Logic.Milawa.Level3.LowerSteps

public section

namespace Silmaril.Milawa.Level3.Variadic.Proofs

open Silmaril.Milawa.Level3.Proofs

private theorem remove_prefix_iff (p f t : Formula) :
    removePrefix p f = some t ↔ f = .por p t := by
  cases f with
  | pequal | pnot => simp [removePrefix]
  | por q body =>
    by_cases h : p = q
    · subst q
      simp [removePrefix]
    · simp [removePrefix, h, Ne.symm h]

private theorem remove_prefix_list_iff (p : Formula) (ps ts : List Formula) :
    ps.mapM (removePrefix p) = some ts ↔ ps = ts.map (Formula.por p) := by
  constructor
  · intro h
    induction ps generalizing ts with
    | nil =>
      simp at h
      subst ts
      rfl
    | cons a as ih =>
      cases head : removePrefix p a <;> cases tail : as.mapM (removePrefix p) <;>
        simp [List.mapM_cons, head, tail] at h
      subst ts
      rw [(remove_prefix_iff p a _).mp head, ih _ tail, List.map_cons]
  · rintro rfl
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp [List.mapM_cons, (remove_prefix_iff p (.por p t) t).mpr rfl, ih]

private theorem disjoined_iff (ctx : Context) (claim first : Formula) (rest : List Formula) :
    check ctx .disjoinedModusPonensList claim (first :: rest) .none = true ↔
      SourceAccepts ctx .disjoinedModusPonensList claim (first :: rest) .none := by
  cases claim with
  | pequal | pnot => simp [check, SourceAccepts]
  | por p goal =>
    simp only [check, SourceAccepts, Formula.por.injEq]
    cases hs : rest.mapM (removePrefix p) with
    | none =>
      constructor
      · simp
      · rintro ⟨_, _, tails, ⟨rfl, rfl⟩, hr, _⟩
        have someTails := (remove_prefix_list_iff p rest tails).mpr hr
        rw [hs] at someTails
        contradiction
    | some ts =>
      simp only [decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨p, goal, ts, ⟨rfl, rfl⟩, (remove_prefix_list_iff p rest ts).mp hs, h⟩
      · rintro ⟨_, _, tails, ⟨rfl, rfl⟩, hr, h⟩
        have sameTails : ts = tails := Option.some.inj (hs.symm.trans
          ((remove_prefix_list_iff p rest tails).mpr hr))
        simpa only [sameTails] using h

private theorem multi_iff (ctx : Context) (claim : Formula) (premises : List Formula)
    (as : List Formula) :
    check ctx .multiAssocExpansion claim premises (.formulas as) = true ↔
      SourceAccepts ctx .multiAssocExpansion claim premises (.formulas as) := by
  cases premises with
  | nil => simp [check, SourceAccepts]
  | cons first remaining =>
    cases remaining with
    | cons => simp [check, SourceAccepts]
    | nil =>
      cases first with
      | pequal | pnot => simp [check, SourceAccepts]
      | por p q =>
        cases h : disjoin as <;> simp [check, SourceAccepts, h, List.all_eq_true, and_assoc]

theorem check_iff_source (ctx : Context) (rule : Rule) (claim : Formula)
    (premises : List Formula) (extras : Extras) :
    check ctx rule claim premises extras = true ↔ SourceAccepts ctx rule claim premises extras := by
  cases rule
  case modusPonensList =>
    cases premises with
    | nil => simp [check, SourceAccepts]
    | cons first rest =>
      cases extras with
      | inherited lower => cases lower <;> simp [check, SourceAccepts]
      | formulas | subset => simp [check, SourceAccepts]
  case disjoinedModusPonensList =>
    cases premises with
    | nil => simp [check, SourceAccepts]
    | cons first rest =>
      cases extras with
      | inherited lower =>
        cases lower
        case none => exact disjoined_iff ctx claim first rest
        all_goals simp [check, SourceAccepts]
      | formulas | subset => simp [check, SourceAccepts]
  case genericSubset =>
    cases premises with
    | nil => simp [check, SourceAccepts]
    | cons first rest =>
      cases rest <;> cases extras <;> simp [check, SourceAccepts, List.all_eq_true, and_assoc]
  case multiAssocExpansion =>
    cases extras with
    | formulas as => exact multi_iff ctx claim premises as
    | inherited | subset => simp [check, SourceAccepts]

private theorem disjoin_wf {ctx : Context} (a : Formula) (as : List Formula)
    (wf : ∀ f ∈ a :: as, f.wellFormed ctx.hasArity = true) :
    (Level1.disjoin a as).wellFormed ctx.hasArity = true := by
  induction as generalizing a with
  | nil => exact wf a (by simp)
  | cons b bs ih =>
    simp only [Level1.disjoin, Formula.wellFormed, Bool.and_eq_true]
    exact ⟨wf a (by simp), ih b (fun f hf => wf f (List.mem_cons_of_mem a hf))⟩

private theorem mp_chain {ctx : Context} (parts : List Formula) (goal : Formula)
    (base : Level1.Derives ctx (hypotheses goal parts))
    (children : ∀ f ∈ parts, Level1.Derives ctx f) : Level1.Derives ctx goal := by
  induction parts with
  | nil => exact base
  | cons p ps ih =>
    have wf := Level1.derives_wellFormed base
    simp only [hypotheses, List.foldr_cons, Formula.wellFormed, Bool.and_eq_true] at wf
    exact ih (modus_ponens (children p (by simp)) base wf.2)
      (fun f hf => children f (List.mem_cons_of_mem p hf))

private theorem disjoined_mp_chain {ctx : Context} (parts : List Formula) (p goal : Formula)
    (base : Level1.Derives ctx (.por p (hypotheses goal parts)))
    (children : ∀ f ∈ parts, Level1.Derives ctx (.por p f)) :
    Level1.Derives ctx (.por p goal) := by
  induction parts with
  | nil => exact base
  | cons q qs ih =>
    have wf := Level1.derives_wellFormed base
    simp only [hypotheses, List.foldr_cons, Formula.wellFormed, Bool.and_eq_true] at wf
    have lowerWf : (Formula.por p (hypotheses goal qs)).wellFormed ctx.hasArity = true := by
      exact Bool.and_eq_true_iff.mpr ⟨wf.1, wf.2.2⟩
    have lowered := disjoined_modus_ponens (children q (by simp)) base lowerWf
    exact ih lowered (fun f hf => children f (List.mem_cons_of_mem q hf))

private theorem insert_disjunct {ctx : Context} {p needle : Formula} (head : Formula)
    (tail : List Formula) (present : needle ∈ head :: tail)
    (wf : ∀ f ∈ head :: tail, f.wellFormed ctx.hasArity = true)
    (base : Level1.Derives ctx (.por p needle)) :
    Level1.Derives ctx (.por p (Level1.disjoin head tail)) := by
  induction tail generalizing head with
  | nil =>
    have same : needle = head := by simpa using present
    simpa [Level1.disjoin, same] using base
  | cons next tail ih =>
    have restWf := disjoin_wf next tail (fun f mem => wf f (List.mem_cons_of_mem head mem))
    have pwf := Level1.derives_wellFormed base
    simp only [Formula.wellFormed, Bool.and_eq_true] at pwf
    by_cases atHead : needle = head
    · subst head
      exact disjoined_right_expansion base (by simp [Formula.wellFormed, pwf.1, pwf.2, restWf]) restWf
    · have lowered := ih next ((List.mem_cons.mp present).resolve_left atHead)
        (fun f mem => wf f (List.mem_cons_of_mem head mem))
      exact disjoined_left_expansion lowered
        (by simp [Formula.wellFormed, pwf.1, wf head (by simp), restWf]) (wf head (by simp))

private theorem implies_disjunction {ctx : Context} (needle head : Formula) (tail : List Formula)
    (mem : needle ∈ head :: tail) (wf : ∀ f ∈ head :: tail, f.wellFormed ctx.hasArity = true) :
    Level1.Derives ctx (.por (.pnot needle) (Level1.disjoin head tail)) := by
  have needleWf := wf needle mem
  have resultWf : (Formula.por (.pnot needle) needle).wellFormed ctx.hasArity = true := by
    simp [Formula.wellFormed, needleWf]
  apply insert_disjunct head tail mem wf
  exact .step (method := .propositionalSchema) (premises := []) (extras := .none)
    (by simp [Level1.step, Level2.syntax_of_arity resultWf, needleWf]) (by simp)

private theorem subset_implication {ctx : Context} (a : Formula) (as : List Formula)
    (b : Formula) (bs : List Formula) (subset : ∀ f ∈ a :: as, f ∈ b :: bs)
    (wf : ∀ f ∈ b :: bs, f.wellFormed ctx.hasArity = true) :
    Level1.Derives ctx (.por (.pnot (Level1.disjoin a as)) (Level1.disjoin b bs)) := by
  induction as generalizing a with
  | nil => exact implies_disjunction a b bs (subset a (by simp)) wf
  | cons next tail ih =>
    have lhs := implies_disjunction a b bs (subset a (by simp)) wf
    have rhs := ih next (fun f mem => subset f (List.mem_cons_of_mem a mem))
    have leftWf := disjoin_wf a (next :: tail) (fun f mem => wf f (subset f mem))
    have rightWf := disjoin_wf b bs wf
    have resultWf : (Formula.por (.pnot (Level1.disjoin a (next :: tail)))
        (Level1.disjoin b bs)).wellFormed ctx.hasArity = true := by
      simp [Formula.wellFormed, leftWf, rightWf]
    exact merge_implications lhs rhs resultWf

private theorem cut_then_commute {ctx : Context} {a p target : Formula}
    (base : Level1.Derives ctx (.por a p))
    (imp : Level1.Derives ctx (.por (.pnot a) target)) :
    Level1.Derives ctx (.por target p) := by
  have wfBase := Level1.derives_wellFormed base
  have wfImp := Level1.derives_wellFormed imp
  simp only [Formula.wellFormed, Bool.and_eq_true] at wfBase wfImp
  have cutWf : (Formula.por p target).wellFormed ctx.hasArity = true := by
    simp [Formula.wellFormed, wfBase.2, wfImp.2]
  have cut : Level1.Derives ctx (.por p target) := by
    apply Level1.Derives.step (method := .cut) (premises := [.por a p, .por (.pnot a) target])
      (extras := .none)
    · simp [Level1.step, Level2.syntax_of_arity cutWf]
    · intro f hf
      simp at hf
      rcases hf with rfl | rfl
      · exact base
      · exact imp
  exact commute_or cut (by simp [Formula.wellFormed, wfBase.2, wfImp.2])

theorem derives_of_source {ctx : Context} {rule : Rule} {claim : Formula}
    {premises : List Formula} {extras : Extras}
    (accepted : SourceAccepts ctx rule claim premises extras)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  cases rule
  case modusPonensList =>
    cases premises <;> cases extras <;> try contradiction
    rename_i first rest inherited
    cases inherited <;> try contradiction
    have eq : first = hypotheses claim rest := accepted
    subst first
    exact mp_chain rest claim (children _ (by simp))
      (fun f hf => children f (List.mem_cons_of_mem _ hf))
  case disjoinedModusPonensList =>
    cases premises <;> cases extras <;> try contradiction
    rename_i first rest inherited
    cases inherited <;> try contradiction
    obtain ⟨p, goal, tails, rfl, rfl, rfl⟩ := accepted
    exact disjoined_mp_chain tails p goal (children _ (by simp))
      (fun f hf => children _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hf)))
  case genericSubset =>
    cases premises with
    | nil => contradiction
    | cons first remaining =>
      cases remaining <;> cases extras <;> try contradiction
      rename_i as bs
      cases as <;> cases bs <;> simp [SourceAccepts, disjoin] at accepted
      rename_i a as b bs
      obtain ⟨rfl, rfl, subset, wf⟩ := accepted
      have imp := subset_implication a as b bs (by simpa using subset) (by simpa using wf)
      exact modus_ponens (children _ (by simp)) imp (disjoin_wf b bs (by simpa using wf))
  case multiAssocExpansion =>
    cases premises with
    | nil => simp [SourceAccepts] at accepted
    | cons first remaining =>
      cases remaining with
      | cons => simp [SourceAccepts] at accepted
      | nil =>
        cases extras with
        | inherited | subset => simp [SourceAccepts] at accepted
        | formulas as =>
          cases first with
          | pequal | pnot => simp [SourceAccepts] at accepted
          | por a p =>
            cases as with
            | nil => simp [SourceAccepts, disjoin] at accepted
            | cons head tail =>
              simp [SourceAccepts, disjoin] at accepted
              obtain ⟨rfl, present, wf⟩ := accepted
              exact cut_then_commute (children _ (by simp))
                (implies_disjunction a head tail (by simpa using present) (by simpa using wf))

end Silmaril.Milawa.Level3.Variadic.Proofs
