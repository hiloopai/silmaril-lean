module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Encodings.Reduction

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings.Proofs

open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Relation (ReflTransGen)

local infixl:70 " ⬝ " => Term.app

public theorem boolean_closed_normal (value : Bool) :
    Closed (boolean value) ∧ BetaNormal (boolean value) := by
  cases value <;> decide

public theorem boolean_apply (value : Bool) {yes no : Term}
    (hy : Closed yes) (hn : Closed no) :
    BetaSteps (boolean value ⬝ yes ⬝ no) (if value then yes else no) := by
  apply betaSteps_iff.mpr
  cases value
  · refine (ReflTransGen.single (Xi.appR (lc hn)
      (contract (lc (boolean_closed_normal false).1) (lc hy) rfl))).tail ?_
    exact contract (lc (term := .lam (.var 0)) (by decide)) (lc hn) rfl
  · have firstStep := contract (lc (boolean_closed_normal true).1) (lc hy)
      (rfl : _ = (toCSLib yes).abs)
    have fnLC := FullBeta.step_lc_r firstStep
    exact (ReflTransGen.single (Xi.appR (lc hn) firstStep)).tail
      (contract fnLC (lc hn) (open_lc 0 _ _ (lc hy)))

public theorem pairValue_closed {a b : Term} (ha : Closed a) (hb : Closed b) :
    Closed (pairValue a b) :=
  ⟨⟨by decide, scoped_of_closed ha 1⟩, scoped_of_closed hb 1⟩

public theorem pairValue_normal_iff (a b : Term) :
    BetaNormal (pairValue a b) ↔ BetaNormal a ∧ BetaNormal b := by
  change (0 + (toCSLib a).countRedexes + (toCSLib b).countRedexes = 0) ↔
    (toCSLib a).countRedexes = 0 ∧ (toCSLib b).countRedexes = 0
  omega

public theorem pair_apply {a b : Term} (ha : Closed a) (hb : Closed b) :
    BetaSteps (pair ⬝ a ⬝ b) (pairValue a b) := by
  apply betaSteps_iff.mpr
  have start := contract (lc (term := pair) (by decide)) (lc ha)
    (rfl : _ = (((bvar 0 : CSLibTerm).app (toCSLib a)).app (bvar 1)).abs.abs)
  refine (ReflTransGen.single (Xi.appR (lc hb) start)).tail ?_
  exact contract (FullBeta.step_lc_r start) (lc hb) (by
    simp [open', openRec_abs, openRec_app, openRec_bvar, open_lc 1 _ _ (lc ha), pairValue, toCSLib])

public theorem pairValue_apply {a b k : Term} (ha : Closed a) (hb : Closed b) (hk : Closed k) :
    BetaStep (pairValue a b ⬝ k) (k ⬝ a ⬝ b) :=
  contract (lc (pairValue_closed ha hb)) (lc hk) (by
    simp [toCSLib, open', openRec_app, openRec_bvar,
      open_lc 0 _ _ (lc ha), open_lc 0 _ _ (lc hb)])

private theorem project {a b : Term} (ha : Closed a) (hb : Closed b) (value : Bool) :
    BetaSteps ((.lam (.app (.var 0) (boolean value))) ⬝ pairValue a b)
      (if value then a else b) := by
  have part := lc (boolean_closed_normal value).1
  have p := lc (pairValue_closed ha hb)
  have step : BetaStep ((.lam (.app (.var 0) (boolean value))) ⬝ pairValue a b)
      (pairValue a b ⬝ boolean value) :=
    contract (LC.abs ∅ _ fun name _ => by
      simpa only [toCSLib, open', openRec_app, openRec_bvar, ite_true,
        open_lc 0 (.fvar name) _ part] using (LC.app (.fvar name) part))
      p (by simp [toCSLib, open', openRec_app, openRec_bvar, open_lc 0 _ _ part])
  exact (ReflTransGen.single step).trans
    ((ReflTransGen.single (pairValue_apply ha hb (boolean_closed_normal value).1)).trans
      (boolean_apply value ha hb))

public theorem first_pairValue {a b : Term} (ha : Closed a) (hb : Closed b) :
    BetaSteps (first ⬝ pairValue a b) a :=
  project ha hb true

public theorem second_pairValue {a b : Term} (ha : Closed a) (hb : Closed b) :
    BetaSteps (second ⬝ pairValue a b) b :=
  project ha hb false

public theorem scott_closed_normal (n : Nat) : Closed (scott n) ∧ BetaNormal (scott n) := by
  induction n with
  | zero => exact boolean_closed_normal true
  | succ n ih =>
    refine ⟨⟨by decide, scoped_of_closed ih.1 2⟩, ?_⟩
    change 0 + (toCSLib (scott n)).countRedexes = 0
    rw [Nat.zero_add]
    exact ih.2

public theorem scottSucc_apply (n : Nat) : BetaStep (scottSucc ⬝ scott n) (scott (n + 1)) :=
  contract (lc (term := scottSucc) (by decide)) (lc (scott_closed_normal n).1) rfl

private theorem scott_succ_apply (n : Nat) {a b : Term} (ha : Closed a) (hb : Closed b) :
    BetaSteps (scott (n + 1) ⬝ a ⬝ b) (b ⬝ scott n) := by
  apply betaSteps_iff.mpr
  have num := lc (scott_closed_normal n).1
  have start := contract (lc (scott_closed_normal (n + 1)).1) (lc ha)
    (show _ = ((bvar 0 : CSLibTerm).app (toCSLib (scott n))).abs by
      simp [toCSLib, open', openRec_abs, openRec_app, openRec_bvar, open_lc 1 _ _ num])
  refine (ReflTransGen.single (Xi.appR (lc hb) start)).tail ?_
  exact contract (FullBeta.step_lc_r start) (lc hb) (by
    simp [toCSLib, open', openRec_app, openRec_bvar, open_lc 0 _ _ num])

public theorem list_closed {items : List Term} (closed : ∀ term ∈ items, Closed term) :
    Closed (list items) := by
  induction items with
  | nil => exact (boolean_closed_normal false).1
  | cons head tail ih =>
    exact pairValue_closed (closed head (List.mem_cons_self ..))
      (ih fun term mem => closed term (List.mem_cons_of_mem head mem))

public theorem list_normal_iff (items : List Term) :
    BetaNormal (list items) ↔ ∀ term ∈ items, BetaNormal term := by
  induction items with
  | nil => simp [list, (boolean_closed_normal false).2]
  | cons head tail ih => simp [list, pairValue_normal_iff, ih]

public theorem list_index {items : List Term} (closed : ∀ term ∈ items, Closed term)
    {index : Nat} {result : Term} (atIndex : items[index]? = some result) :
    BetaSteps (list items ⬝ scott index) result := by
  induction items generalizing index with
  | nil => simp at atIndex
  | cons head tail ih =>
    have headClosed := closed head (List.mem_cons_self ..)
    have tailElementsClosed : ∀ term ∈ tail, Closed term :=
      fun term mem => closed term (List.mem_cons_of_mem head mem)
    have tailClosed := list_closed tailElementsClosed
    have pairStep := pairValue_apply headClosed tailClosed (scott_closed_normal index).1
    cases index with
    | zero =>
      have eq : head = result := Option.some.inj atIndex
      subst result
      exact (ReflTransGen.single pairStep).trans (boolean_apply true headClosed tailClosed)
    | succ index =>
      exact (ReflTransGen.single pairStep).trans
        ((scott_succ_apply index headClosed tailClosed).trans (ih tailElementsClosed atIndex))

private theorem bitList_elements {bits : List Bool} {term : Term}
    (mem : term ∈ bits.map (fun bit => boolean (!bit))) : Closed term ∧ BetaNormal term := by
  obtain ⟨bit, _, rfl⟩ := List.mem_map.mp mem
  exact boolean_closed_normal (!bit)

public theorem bitList_closed_normal (bits : List Bool) :
    Closed (bitList bits) ∧ BetaNormal (bitList bits) :=
  ⟨list_closed fun _ mem => (bitList_elements mem).1,
    (list_normal_iff _).mpr fun _ mem => (bitList_elements mem).2⟩

public theorem bitList_index {bits : List Bool} {index : Nat} {bit : Bool}
    (atIndex : bits[index]? = some bit) :
    ∃ steps, HaltsIn (bitList bits ⬝ scott index) steps (boolean (!bit)) := by
  apply exists_haltsIn_iff.mpr
  refine ⟨⟨(bitList_closed_normal bits).1, (scott_closed_normal index).1⟩, ?_,
    (boolean_closed_normal (!bit)).2⟩
  exact list_index (fun _ mem => (bitList_elements mem).1) (by simp [List.getElem?_map, atIndex])

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings.Proofs
