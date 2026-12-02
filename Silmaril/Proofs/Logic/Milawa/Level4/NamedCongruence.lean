module

public import Silmaril.Logic.Milawa.Level4.NamedCongruence.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.ClauseRuleSupport
import Silmaril.Proofs.Logic.Milawa.Level4.Propositional

public section

namespace Silmaril.Milawa.Level4.NamedCongruence.Proofs

open Formula (pequal por pnot)
open Level1 (Derives)
open Level4.Proofs.ClauseRuleSupport
open Level4.Proofs.Propositional

private theorem zipArgs_ofPairs (pairs : List (Term × Term)) :
    zipArgs (Arguments.ofList (pairs.map Prod.fst)) (Arguments.ofList (pairs.map Prod.snd)) =
      some pairs := by
  induction pairs with
  | nil => rfl
  | cons hd tail ih =>
    cases hd
    simp [zipArgs, Arguments.ofList, ih]

theorem sourceOk_iff (ctx : Context) (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk ctx method claim premises extrasNil = true ↔ SourceGuard ctx method claim premises extrasNil := by
  constructor
  · intro ok
    obtain ⟨rest, h⟩ := Bool.and_eq_true_iff.mp ok
    have ⟨extra, wf⟩ := Bool.and_eq_true_iff.mp rest
    clear ok
    split at h
    · rename_i side name pairs _
      exact ⟨extra, wf, side, name, pairs, of_decide_eq_true h⟩
    · contradiction
  · rintro ⟨extra, wf, side, name, pairs, rfl, rfl, rfl⟩
    cases side <;> simp only [under, applicationEquality, equalFormula, equalTerm, Object.truth] at wf <;>
      simp [sourceOk, methodFor, under, applicationEquality, equalFormula, equalTerm, parseClaim,
        parseNamedCalls, Object.truth, zipArgs_ofPairs, extra, wf]

variable {ctx : Context}

private theorem partsWf {side : Option Formula} {f : Formula}
    (h : (under side f).wellFormed ctx.hasArity = true) :
    f.wellFormed ctx.hasArity = true :=
  match side with
  | none => h
  | some _ => (Bool.and_eq_true_iff.mp h).2

private theorem equalParts {a b : Term} (h : (equalFormula a b).wellFormed ctx.hasArity = true) :
    TermOk ctx (equalTerm a b) ∧ TermOk ctx a ∧ TermOk ctx b := by
  have callWf := (Bool.and_eq_true_iff.mp h).1
  have args := (Bool.and_eq_true_iff.mp callWf).2
  exact ⟨callWf, (Bool.and_eq_true_iff.mp args).1,
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp args).2).1⟩

private theorem fromEqual (facts : Wrapper.Facts ctx) (side : Option Formula) {a b : Term}
    (h : Derives ctx (under side (equalFormula a b))) : Derives ctx (under side (pequal a b)) := by
  have ⟨callWf, wa, wb⟩ := equalParts (partsWf (f := equalFormula a b) (Level1.derives_wellFormed h))
  have rule := notBoth facts callWf
  have diff := commute (equalWhenDiff facts wa wb)
  cases side with
  | none => exact applyNegative (applyImplication h rule) diff
  | some _ => exact useNegative (usePositive h rule) diff

private theorem toEqual (facts : Wrapper.Facts ctx) (side : Option Formula) {a b : Term}
    (h : Derives ctx (under side (pequal a b))) : Derives ctx (under side (equalFormula a b)) := by
  have ⟨wa, wb⟩ := Bool.and_eq_true_iff.mp
    (partsWf (f := pequal a b) (Level1.derives_wellFormed h))
  have rule := equalWhenSame facts wa wb
  cases side with
  | none => exact applyImplication h rule
  | some _ => exact usePositive h rule

private def conditions (pairs : List (Term × Term)) (claim : Formula) : Formula :=
  pairs.foldr (fun (a, b) f => por (pnot (pequal a b)) f) claim

private theorem toList_ofList (ts : List Term) : (Arguments.ofList ts).toList = ts := by
  induction ts <;> simp_all [Arguments.ofList, Arguments.toList]

private theorem functionalMatches (pairs : List (Term × Term)) (name : String) (left right : List Term) :
    Level1.functionalEqualityOk left right
      (conditions pairs (pequal
        (.call name (Arguments.ofList (left.reverse ++ pairs.map Prod.fst)))
        (.call name (Arguments.ofList (right.reverse ++ pairs.map Prod.snd))))) = true := by
  induction pairs generalizing left right with
  | nil => simp [conditions, Level1.functionalEqualityOk, toList_ofList]
  | cons ab tail ih =>
    obtain ⟨a, b⟩ := ab
    simpa [conditions, Level1.functionalEqualityOk, List.reverse_cons, List.append_assoc]
      using ih (a :: left) (b :: right)

private theorem conditionsWf (pairs : List (Term × Term)) (claim : Formula)
    (wf : claim.wellFormed ctx.hasArity = true) (side : Option Formula)
    (rows : ∀ ab ∈ pairs, Derives ctx (under side (pequal ab.1 ab.2))) :
    (conditions pairs claim).wellFormed ctx.hasArity = true := by
  induction pairs with
  | nil => exact wf
  | cons ab tail ih =>
    exact porOk (partsWf (f := pequal ab.1 ab.2) (Level1.derives_wellFormed (rows ab (by simp))))
      (ih (fun p h => rows p (List.mem_cons_of_mem _ h)))

private theorem discharge (pairs : List (Term × Term)) (side : Option Formula) {claim : Formula}
    (rows : ∀ ab ∈ pairs, Derives ctx (under side (pequal ab.1 ab.2)))
    (pf : Derives ctx (under side (conditions pairs claim))) : Derives ctx (under side claim) := by
  induction pairs with
  | nil => exact pf
  | cons ab tail ih =>
    have eq := rows ab (by simp)
    apply ih (fun p h => rows p (List.mem_cons_of_mem _ h))
    cases side with
    | none => exact applyImplication eq pf
    | some _ => exact applyDisjoined eq pf

private theorem congruence (facts : Wrapper.Facts ctx) (side : Option Formula)
    (name : String) (pairs : List (Term × Term))
    (wf : (under side (applicationEquality name pairs)).wellFormed ctx.hasArity = true)
    (children : ∀ f ∈ argumentRows side pairs, Derives ctx f) :
    Derives ctx (under side (applicationEquality name pairs)) := by
  have ⟨_, wa, wb⟩ := equalParts (partsWf (f := applicationEquality name pairs) wf)
  let g := pequal (.call name (Arguments.ofList (pairs.map Prod.fst)))
    (.call name (Arguments.ofList (pairs.map Prod.snd)))
  have rows : ∀ ab ∈ pairs, Derives ctx (under side (pequal ab.1 ab.2)) := by
    intro ab mem
    exact fromEqual facts side (children _ (List.mem_map_of_mem mem))
  have fnGuard : Level1.functionalEqualityOk [] [] (conditions pairs g) = true := by
    simpa [g] using functionalMatches pairs name [] []
  have fnWf := conditionsWf pairs g (pequalOk wa wb) side rows
  have rule : Derives ctx (conditions pairs g) :=
    .step (method := .functionalEquality) (premises := []) (extras := .none)
      (by simp [Level1.step, fnWf, fnGuard, formulaSyntax fnWf]) (by simp)
  have adapted : Derives ctx (under side (conditions pairs g)) := by
    cases side with
    | none => exact rule
    | some _ => exact expandWf (Bool.and_eq_true_iff.mp wf).1 rule
  exact toEqual facts side (discharge pairs side rows adapted)

theorem derives {method : String} {claim : Formula} {premises : List Formula} {extrasNil : Bool}
    (facts : Wrapper.Facts ctx) (checked : sourceOk ctx method claim premises extrasNil = true)
    (children : ∀ f ∈ premises, Derives ctx f) : Derives ctx claim := by
  obtain ⟨_, wf, side, name, pairs, _, rfl, rfl⟩ :=
    (sourceOk_iff ctx method claim premises extrasNil).mp checked
  exact congruence facts side name pairs wf children

end Silmaril.Milawa.Level4.NamedCongruence.Proofs
