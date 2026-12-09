module

public import Silmaril.Logic.Temporal.TLA.DataElab.StringSequences.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.StringSequences.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms

public section

namespace Silmaril.Logic.Temporal.TLA.DataElab.StringSequenceProofs

open Resolution Data.Tagged
open DataElab.Tagged (NumericPrimitive Policy)
open StringSequences

universe u

variable (policy : Policy.{u}) (collection : Tagged.CollectionPolicy.{u}) (repertoire : Repertoire)
  (valuation : Valuation Value.{u})

local notation "E" => StringSequences.eval policy collection repertoire valuation
local notation "Denotes" => StringSequences.Denotes policy collection repertoire

private theorem slices_apply {id : BindingId} {op : NumericPrimitive}
    (found : Sequences.parsedNumericAt id = some op)
    (admitted : Sequences.Slices.signature id = some op.arity) (args : List Value.{u}) :
    (Sequences.Slices.external policy id op.arity admitted).apply args =
      (policy.primitive op).apply args := by
  revert admitted
  unfold Sequences.Slices.signature Sequences.Slices.external
  rw [found]
  exact fun admitted => rfl

theorem external_apply {id : BindingId} {op : NumericPrimitive}
    (found : Sequences.parsedNumericAt id = some op) (admitted : signature id = some op.arity)
    (args : List Value.{u}) :
    (external policy repertoire id op.arity admitted).apply args = (policy.primitive op).apply args := by
  have ne : id ≠ Strings.stringId := by
    rintro rfl
    simp [Sequences.parsedNumericAt, Strings.stringId] at found
  simp only [external, ne, ↓reduceDIte]
  exact slices_apply policy found _ args

private theorem eval_list (args : List Expr) (w : Nat → Value.{u}) :
    Term.evalList (policy.collectionOperations collection) policy.booleans (external policy repertoire)
      valuation args w valuation.flexible = args.map (E · w) := by
  induction args with
  | nil => rfl
  | cons hd tl ih => simp only [Term.evalList, List.map_cons, ih, StringSequences.eval]

theorem eval_numeric (unit : Nat) (op : NumericPrimitive) (found) (args : List Expr)
    (w : Nat → Value.{u}) :
    E (numeric unit op found args) w = (policy.primitive op).apply (args.map (E · w)) := by
  simp only [StringSequences.eval, numeric, Term.eval]
  rw [eval_list]
  exact external_apply policy repertoire found _ _

theorem eval_lenTerm (slot : Nat) {s : Expr} {v : Value.{u}}
    (hs : Denotes valuation s v) (w : Nat → Value.{u}) :
    E (lenTerm slot s) w = Value.lenChoice policy.numeric policy.choice v := by
  have nats : E natTerm w = .set SetData.naturals := by
    rw [natTerm, eval_numeric]
    exact Tagged.Policy.naturals_apply _
  have range (n : Value.{u}) :
      E (intervalTerm (.numeral 1) (.witness slot)) (withWitness w slot n) =
        Value.interval policy.numeric (.integer 1) n := by
    rw [intervalTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.interval_apply]
    simp [StringSequences.eval, Term.eval, withWitness, Operations.base, Tagged.Policy.collectionOperations]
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
    (h₁ : Denotes valuation s₁ s) (h₂ : Denotes valuation s₂ s)
    (h₃ : Denotes valuation s₃ s) (h₄ : Denotes valuation s₄ s)
    (k₁ : Denotes valuation t₁ t) (k₂ : Denotes valuation t₂ t)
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
      eval_lenTerm policy collection repertoire valuation a h₁, eval_lenTerm policy collection repertoire valuation b k₁,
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
    simp [StringSequences.eval, Term.eval, env, withWitness]
  have guard : E (leqTerm (.witness key) (lenTerm c s₂)) env =
      policy.booleans.ofProp (j ≤ la) := by
    rw [leqTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.le_apply, load,
      eval_lenTerm policy collection repertoire valuation c h₂, ls, Value.le_integer, Tagged.Policy.ofProp_eq]
  have offset : E (minusTerm (.witness key) (lenTerm d s₄)) env =
      Value.sub policy.numeric (.integer j) (.integer la) := by
    rw [minusTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.sub_apply, load,
      eval_lenTerm policy collection repertoire valuation d h₄, ls]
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
    (hs : Denotes valuation s v)
    (hm₁ : Denotes valuation m₁ (.integer m))
    (hn : Denotes valuation n (.integer k))
    (hm₂ : Denotes valuation m₂ (.integer m)) (w : Nat → Value.{u}) :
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
  simp [StringSequences.eval, Term.eval, withWitness, Operations.base, Tagged.Policy.collectionOperations]

theorem eval_stringSet (w : Nat → Value.{u}) :
    E stringSet w = .set (SetData.strings repertoire) := by
  change (external policy repertoire Strings.stringId 0 stringId_admitted).apply [] = _
  simp only [external, ↓reduceDIte]
  rfl

end Silmaril.Logic.Temporal.TLA.DataElab.StringSequenceProofs
