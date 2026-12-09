module

import Silmaril.ProofFormats.ACL2.AppendToNil.Thms

namespace Silmaril.ProofFormats.ACL2.AppendToNil.Countermodel

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Recursive

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

/-- The current primitive interface admits a CONSP value outside the image of CONS. -/
inductive Tree where
  | nil | truth | extra
  | cons (head tail : Tree)
  deriving DecidableEq

def car : Tree → Tree
  | .cons head _ => head
  | _ => .nil

def cdr : Tree → Tree
  | .cons _ tail => tail
  | _ => .nil

def consp : Tree → Bool
  | .cons .. | .extra => true
  | _ => false

def primitives : Primitives where
  Value := Tree
  nil := .nil
  truth := .truth
  integer _ := .nil
  cons := .cons
  car := car
  cdr := cdr
  consp := consp
  truth_ne_nil := by decide
  consp_nil := rfl
  consp_truth := rfl
  consp_cons _ _ := rfl
  car_cons _ _ := rfl
  cdr_cons _ _ := rfl
  car_atom x h := by cases x <;> simp_all [consp, car]
  cdr_atom x h := by cases x <;> simp_all [consp, cdr]

def size : Tree → Nat
  | .cons _ t => size t + 1
  | .extra => 1
  | _ => 0

def cdrSize : CdrSize primitives where
  size := size
  cdr_lt x h := by cases x <;> simp_all [primitives, consp, cdr, size]

theorem noReconstruction :
    ¬ ∀ x : Tree, consp x = true → .cons (car x) (cdr x) = x := by
  intro reconstruct
  cases reconstruct .extra rfl

abbrev model := admittedModel cdrSize

theorem models : world.Models model := admittedModels cdrSize

def isList (x : Tree) : Tree := (trueModel cdrSize).interpret (trueBlock.symbol trueSelf) ![x]
def append (x y : Tree) : Tree := model.interpret appendSymbol ![x, y]

theorem isListEquation (x : Tree) :
    isList x = if consp x then isList (cdr x) else primitives.equal x .nil := by
  have equation := trueBlock.equation_holds (trueTerminates cdrSize) trueSelf
  have h := (Sentence.holds_eq _ _ _).1 equation ![x]
  change isList x = primitives.ite (primitives.ofBool (consp x))
    ((trueModel cdrSize).interpret (trueBlock.symbol trueSelf) _) (primitives.equal x .nil) at h
  cases hc : consp x with
  | false => simpa [hc, Primitives.ite, Primitives.ofBool] using h
  | true =>
    simp only [hc, Primitives.ite, Primitives.ofBool, ite_true, primitives.truth_ne_nil] at h
    refine h.trans (congrArg (fun args : Fin 1 → Tree =>
      (trueModel cdrSize).interpret (trueBlock.symbol trueSelf) args) ?_)
    exact funext (Fin.forall_fin_one.2 rfl)

theorem appendEquation (x y : Tree) :
    append x y = if consp x then .cons (car x) (append (cdr x) y) else y := by
  have equation := appendBlock.equation_holds (appendTerminates cdrSize) appendSelf
  have h := (Sentence.holds_eq _ _ _).1 equation ![x, y]
  change append x y = primitives.ite (primitives.ofBool (consp x))
    (Tree.cons (car x) (model.interpret appendSymbol _)) y at h
  cases hc : consp x with
  | false => simpa [hc, Primitives.ite, Primitives.ofBool] using h
  | true =>
    simp only [hc, Primitives.ite, Primitives.ofBool, ite_true, primitives.truth_ne_nil] at h
    refine h.trans (congrArg (fun args : Fin 2 → Tree =>
      Tree.cons (car x) (model.interpret appendSymbol args)) ?_)
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

theorem extraIsList : isList .extra = .truth := by
  rw [isListEquation]
  change isList .nil = .truth
  rw [isListEquation]
  rfl

theorem extraAppend : append .extra .nil = .cons .nil .nil := by
  rw [appendEquation]
  change Tree.cons .nil (append .nil .nil) = _
  rw [appendEquation]
  rfl

theorem targetMatches : exportedTarget = target := by
  have args : (fun _ : Fin 1 => Term.var (0 : Fin 1)) =
      (fun i => (![Term.var (0 : Fin 1)] i).map appendBlock.inclusion) :=
    funext (Fin.forall_fin_one.2 rfl)
  exact congrArg (fun actuals => Sentence.mk 1
    ((Term.app trueSymbol actuals).implies (.equal appendTerm (.var 0)))) args

theorem targetFails : ¬ exportedTarget.Holds model := by
  rw [targetMatches]
  intro h
  let env : Fin 1 → Tree := ![.extra]
  have falseAtExtra := h env
  have listValue : oldPredicate.eval (trueModel cdrSize) env = isList .extra := by
    refine congrArg (fun args : Fin 1 → Tree =>
      (trueModel cdrSize).interpret (trueBlock.symbol trueSelf) args) ?_
    exact funext (Fin.forall_fin_one.2 rfl)
  have appendValue : appendTerm.eval model env = append .extra .nil := by
    refine congrArg (fun args : Fin 2 → Tree => model.interpret appendSymbol args) ?_
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  change primitives.ite ((oldPredicate.map appendBlock.inclusion).eval model env)
    (primitives.ite (primitives.equal (appendTerm.eval model env) .extra) .truth .nil)
    .truth ≠ .nil at falseAtExtra
  rw (config := { transparency := .default })
    [appendBlock.eval_map (appendTerminates cdrSize) env oldPredicate, listValue,
    appendValue, extraIsList, extraAppend] at falseAtExtra
  exact falseAtExtra rfl

theorem noPiConsequence : ¬ world.presentation.Derives ∅ exportedTarget := by
  intro proof
  apply targetFails
  exact proof.sound model fun p hp => hp.elim (fun h => models p (Or.inl h)) False.elim

theorem noTheoremEvent (proof : world.Provable exportedTarget) : False :=
  targetFails (proof.sound model models)

theorem noBookPublishes {V : World} (book : Book world V) {name : Name}
    (entry : V.theoremAt name = some (exportedTarget.map book.extension.presentation.signature)) :
    False := by
  obtain ⟨expanded, hExpanded, reduct⟩ := book.expand model models
  have holds := hExpanded _ (Or.inr ⟨name, entry⟩)
  have reduced := (exportedTarget.holds_map book.extension.presentation.signature expanded).1 holds
  exact targetFails (reduct ▸ reduced)

theorem excludedByStructuralProfile : ¬ Structural.Laws model.primitives :=
  fun laws => noReconstruction laws.reconstruct

#print axioms models
#print axioms noPiConsequence
#print axioms noBookPublishes
#print axioms excludedByStructuralProfile

end Silmaril.ProofFormats.ACL2.AppendToNil.Countermodel
