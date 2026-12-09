module

public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms
import Silmaril.Logic.Temporal.TLA.DataElab.Case.Thms

public section

namespace Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SliceProofs

open Resolution Data.Tagged
open DataElab.Tagged (NumericPrimitive Policy)
open Slices

universe u

variable (policy : Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (valuation : Valuation Value.{u})

local notation "E" => Slices.eval policy collection valuation

theorem external_apply {id : BindingId} {op : NumericPrimitive}
    (found : Sequences.parsedNumericAt id = some op) (admitted : Slices.signature id = some op.arity)
    (args : List Value.{u}) :
    (Slices.external policy id op.arity admitted).apply args = (policy.primitive op).apply args := by
  revert admitted
  unfold Slices.signature Slices.external
  rw [found]
  exact fun admitted => rfl

private theorem eval_list (args : List Expr) (w : Nat → Value.{u}) :
    Term.evalList (policy.collectionOperations collection) policy.booleans (Slices.external policy)
      valuation args w valuation.flexible = args.map (E · w) := by
  induction args with
  | nil => rfl
  | cons hd tl ih => simp only [Term.evalList, List.map_cons, ih, Slices.eval]

theorem eval_numeric (unit : Nat) (op : NumericPrimitive) (found) (args : List Expr)
    (w : Nat → Value.{u}) :
    E (numeric unit op found args) w = (policy.primitive op).apply (args.map (E · w)) := by
  simp only [Slices.eval, numeric, Term.eval]
  rw [eval_list]
  exact external_apply policy found _ _

theorem eval_lenTerm (slot : Nat) {s : Expr} {v : Value.{u}}
    (hs : Denotes policy collection valuation s v) (w : Nat → Value.{u}) :
    E (lenTerm slot s) w = Value.lenChoice policy.numeric policy.choice v := by
  have nats : E natTerm w = .set SetData.naturals := by
    rw [natTerm, eval_numeric]
    exact Tagged.Policy.naturals_apply _
  have range (n : Value.{u}) :
      E (intervalTerm (.numeral 1) (.witness slot)) (withWitness w slot n) =
        Value.interval policy.numeric (.integer 1) n := by
    rw [intervalTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.interval_apply]
    simp [Slices.eval, Term.eval, withWitness, Operations.base, Tagged.Policy.collectionOperations]
  unfold lenTerm
  change policy.choice.choose (fun n => n.mem (E natTerm w) ∧
    policy.booleans.holds (policy.booleans.ofProp
      (Value.domain policy.numeric (E s (withWitness w slot n)) =
        E (intervalTerm (.numeral 1) (.witness slot)) (withWitness w slot n)))) = _
  simp only [nats, hs _, range, Booleans.holds_ofProp]
  rfl

/-- Two graph constructors agree when their bodies agree on the domain. -/
private theorem ofFn_congr {s : SetData.{u}} {f g : Value.{u} → Value.{u}}
    (h : ∀ x, s.mem x → f x = g x) : Graph.ofFn s f = Graph.ofFn s g :=
  Graph.ext_of_domain_lookup (by simp) fun x hx => by
    rw [Graph.domain_ofFn] at hx
    rw [Graph.lookup_ofFn hx, Graph.lookup_ofFn hx, h x hx]

private theorem eval_function {key : Nat} {site : Site} {binder : BindingId} {bound body : Expr}
    {w : Nat → Value.{u}} :
    E (.function rfl site binder key bound body) w =
      (policy.collectionOperations collection).function (E bound w)
        (fun x => E body (withWitness w key x)) := rfl

theorem eval_concatTerm {key a b c d : Nat} {s₁ t₁ s₂ s₃ t₂ s₄ : Expr} {s t : Value.{u}}
    {la lb : Int}
    (h₁ : Denotes policy collection valuation s₁ s) (h₂ : Denotes policy collection valuation s₂ s)
    (h₃ : Denotes policy collection valuation s₃ s) (h₄ : Denotes policy collection valuation s₄ s)
    (k₁ : Denotes policy collection valuation t₁ t) (k₂ : Denotes policy collection valuation t₂ t)
    (ls : Value.lenChoice policy.numeric policy.choice s = .integer la)
    (lt : Value.lenChoice policy.numeric policy.choice t = .integer lb) (w : Nat → Value.{u}) :
    E (concatTerm key a b c d s₁ t₁ s₂ s₃ t₂ s₄) w = Value.concatBody policy.numeric s t la lb := by
  classical
  have bound : E (intervalTerm (.numeral 1) (plusTerm (lenTerm a s₁) (lenTerm b t₁))) w =
      .set (SetData.intRange 1 (la + lb)) := by
    rw [intervalTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.interval_apply]
    rw [plusTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.add_apply,
      eval_lenTerm policy collection valuation a h₁, eval_lenTerm policy collection valuation b k₁,
      ls, lt, Value.add_integer]
    exact Value.interval_integer _ _ _
  rw [concatTerm, eval_function, bound, Value.concatBody]
  simp only [Tagged.Policy.collectionOperations, Value.asSet_set]
  apply congrArg Value.function
  apply ofFn_congr
  intro x hx
  obtain ⟨j, rfl, _, _⟩ := (SetData.mem_intRange _ _).mp hx
  let env := withWitness w key (.integer j)
  have load : E (.witness key) env = .integer j := by
    simp [Slices.eval, Term.eval, env, withWitness]
  have guard : E (leqTerm (.witness key) (lenTerm c s₂)) env =
      policy.booleans.ofProp (j ≤ la) := by
    rw [leqTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.le_apply, load,
      eval_lenTerm policy collection valuation c h₂, ls, Value.le_integer, Tagged.Policy.ofProp_eq]
  have offset : E (minusTerm (.witness key) (lenTerm d s₄)) env =
      Value.sub policy.numeric (.integer j) (.integer la) := by
    rw [minusTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.sub_apply, load,
      eval_lenTerm policy collection valuation d h₄, ls]
  change (if policy.booleans.IsBoolean (E (leqTerm (.witness key) (lenTerm c s₂)) env) then
      if policy.booleans.holds (E (leqTerm (.witness key) (lenTerm c s₂)) env) then
        Value.apply policy.numeric (E s₃ env) (E (.witness key) env)
      else Value.apply policy.numeric (E t₂ env) (E (minusTerm (.witness key) (lenTerm d s₄)) env)
    else policy.booleans.invalid .conditional [_, _, _]) = _
  rw [guard, ite_eq_left (Booleans.isBoolean_ofProp _ _), h₃ _, k₂ _, load, offset, Value.le_integer,
    Value.isTrue_ofProp]
  simp only [Booleans.holds_ofProp]
  by_cases inside : j ≤ la <;> simp [inside]

theorem eval_subSeqTerm {key : Nat} {s m₁ n m₂ : Expr} {v : Value.{u}} {m k : Int}
    (hs : Denotes policy collection valuation s v)
    (hm₁ : Denotes policy collection valuation m₁ (.integer m))
    (hn : Denotes policy collection valuation n (.integer k))
    (hm₂ : Denotes policy collection valuation m₂ (.integer m)) (w : Nat → Value.{u}) :
    E (subSeqTerm key s m₁ n m₂) w = Value.subSeq policy.numeric v m k := by
  have bound : E (intervalTerm (.numeral 1) (plusTerm (.numeral 1) (minusTerm n m₁))) w =
      .set (SetData.intRange 1 (1 + (k - m))) := by
    rw [intervalTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.interval_apply]
    rw [plusTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.add_apply]
    rw [minusTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.sub_apply, hn w, hm₁ w, Value.sub_integer]
    change Value.interval policy.numeric (.integer 1)
      (Value.add policy.numeric (.integer 1) (.integer (k - m))) = _
    simp
  rw [subSeqTerm, eval_function, bound, Value.subSeq]
  simp only [Tagged.Policy.collectionOperations, Value.asSet_set]
  apply congrArg Value.function
  congr 1
  funext x
  change Value.apply policy.numeric (E s _) (E (plusTerm (.witness key) (minusTerm m₂ (.numeral 1))) _) = _
  rw [hs _, plusTerm, eval_numeric]
  simp only [List.map_cons, List.map_nil, Tagged.Policy.add_apply]
  rw [minusTerm, eval_numeric]
  simp only [List.map_cons, List.map_nil, Tagged.Policy.sub_apply, hm₂ _]
  simp [Slices.eval, Term.eval, withWitness, Operations.base, Tagged.Policy.collectionOperations]

theorem eval_headTerm {s : Expr} {v : Value.{u}} (hs : Denotes policy collection valuation s v)
    (w : Nat → Value.{u}) :
    E (headTerm s) w = Value.apply policy.numeric v (.integer 1) := by
  change Value.apply policy.numeric (E s w) (.integer 1) = _
  rw [hs w]

theorem eval_tailArmTerm {key slot : Nat} {s₂ s₃ : Expr} {v : Value.{u}} {n : Int}
    (h₂ : Denotes policy collection valuation s₂ v) (h₃ : Denotes policy collection valuation s₃ v)
    (len : Value.lenChoice policy.numeric policy.choice v = .integer n) (w : Nat → Value.{u}) :
    E (tailArmTerm key slot s₂ s₃) w = Value.tailBody policy.numeric v n := by
  have bound : E (intervalTerm (.numeral 1) (minusTerm (lenTerm slot s₂) (.numeral 1))) w =
      .set (SetData.intRange 1 (n - 1)) := by
    rw [intervalTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.interval_apply]
    rw [minusTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.sub_apply,
      eval_lenTerm policy collection valuation slot h₂, len]
    change Value.interval policy.numeric (.integer 1) (Value.sub policy.numeric (.integer n) (.integer 1)) = _
    simp
  rw [tailArmTerm, eval_function, bound, Value.tailBody]
  simp only [Tagged.Policy.collectionOperations, Value.asSet_set]
  apply congrArg Value.function
  congr 1
  funext x
  change Value.apply policy.numeric (E s₃ _) (E (plusTerm (.witness key) (.numeral 1)) _) = _
  rw [h₃ _, plusTerm, eval_numeric]
  simp only [List.map_cons, List.map_nil, Tagged.Policy.add_apply]
  simp [Slices.eval, Term.eval, withWitness, Operations.base, Tagged.Policy.collectionOperations]

/-- A one-arm CASE without OTHER selects its result exactly when the guard holds. -/
private theorem evalCase_single_ofProp (p : Prop) [Decidable p] (yes : Value.{u}) :
    policy.booleans.evalCase policy.choice [(policy.booleans.ofProp p, yes)] none =
      if p then yes else policy.choice.noWitness := by
  by_cases h : p
  · simp only [h, ite_true, Booleans.ofProp_true]
    exact policy.booleans.evalCase_single_true policy.choice yes none
  · simp only [h, ite_false, Booleans.ofProp_false]
    apply policy.booleans.evalCase_no_true policy.choice
    · simp [Booleans.IsBoolean]
    · simp [Tagged.Policy.booleans, Value.boolean_injective.eq_iff]

open Classical in
theorem eval_tailTerm {key slot : Nat} {s₁ s₂ s₃ : Expr} {v : Value.{u}}
    (h₁ : Denotes policy collection valuation s₁ v) (w : Nat → Value.{u}) :
    E (tailTerm key slot s₁ s₂ s₃) w =
      if v = .tuple [] then policy.choice.noWitness else E (tailArmTerm key slot s₂ s₃) w := by
  change policy.booleans.evalCase policy.choice
    [(policy.booleans.ofProp ¬(E s₁ w = Value.tuple []), E (tailArmTerm key slot s₂ s₃) w)] none = _
  rw [evalCase_single_ofProp, h₁ w]
  by_cases h : v = .tuple [] <;> simp [h]

end Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SliceProofs
