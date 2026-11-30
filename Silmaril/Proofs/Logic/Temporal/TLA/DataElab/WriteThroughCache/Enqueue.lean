module

public import Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Defs

namespace Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache.EnqueueProofs

open Resolution Data.Tagged

universe u

local macro "resolve_numeric" : tactic => `(tactic|
  simp [Sequences.parsedOperatorAt, Sequences.parsedLenId, Sequences.parsedNumericAt,
    Sequences.naturalsId, Sequences.sequencesId, Sequences.revision, List.lookup])
variable (policy : Tagged.Policy.{u}) (invalid : Tagged.CollectionPolicy.{u})

private noncomputable def chooseLength (queue : Value.{u}) : Value.{u} :=
  policy.choice.choose (fun n => n.mem (.set SetData.naturals) ∧
    queue.domain policy.numeric = Value.interval policy.numeric (.integer 1) n)

private theorem chooseLength_tuple (xs : List Value.{u}) :
    chooseLength policy (.tuple xs) = .integer xs.length := by
  have witness : (Value.integer.{u} xs.length).mem (.set SetData.naturals) ∧
      (Value.tuple xs).domain policy.numeric =
        Value.interval policy.numeric (.integer 1) (.integer xs.length) :=
    ⟨Value.mem_set.mpr (SetData.mem_naturals.mpr ⟨xs.length, rfl⟩), by simp [Value.tuple]⟩
  obtain ⟨nat, range⟩ := policy.choice.witness (p := fun n => n.mem (.set SetData.naturals) ∧
    (Value.tuple xs).domain policy.numeric = Value.interval policy.numeric (.integer 1) n) ⟨_, witness⟩
  change (chooseLength policy (.tuple xs)).mem (.set SetData.naturals) at nat
  change (Value.tuple xs).domain policy.numeric =
    Value.interval policy.numeric (.integer 1) (chooseLength policy (.tuple xs)) at range
  obtain ⟨n, hn⟩ := SetData.mem_naturals.mp (Value.mem_set.mp nat)
  rw [← hn] at range ⊢
  have ranges : SetData.intRange.{u} 1 xs.length = SetData.intRange 1 n :=
    Value.set_injective (by simpa [Value.tuple] using range)
  have le {a b : Nat} (same : SetData.intRange.{u} 1 a = SetData.intRange 1 b) : a ≤ b := by
    by_cases zero : a = 0
    · omega
    have point := (SetData.integer_mem_intRange.{u} 1 a a).mpr ⟨by omega, le_rfl⟩
    rw [same] at point
    have := ((SetData.integer_mem_intRange.{u} 1 b a).mp point).2
    omega
  rw [Nat.le_antisymm (le ranges.symm) (le ranges)]

open Classical in
private theorem concat_singleton (xs : List Value.{u}) (entry : Value.{u}) :
    (policy.collectionOperations invalid).function
      (.set (SetData.intRange 1 ((xs.length : Int) + 1)))
      (fun k => if policy.booleans.holds (Value.le policy.numeric k (.integer xs.length)) then
        (Value.tuple xs).apply policy.numeric k
      else (Value.tuple [entry]).apply policy.numeric (Value.sub policy.numeric k (.integer xs.length))) =
    .tuple (xs ++ [entry]) := by
  classical
  simp only [Tagged.Policy.collectionOperations, Value.asSet_set, Value.tuple]
  apply congrArg Value.function
  apply Graph.ext_of_domain_lookup
  · simp
  · intro k hk
    rw [Graph.domain_ofFn] at hk
    obtain ⟨j, rfl, lo, hi⟩ := (SetData.mem_intRange _ _).mp hk
    let i := (j - 1).toNat
    have key : (↑(i + 1) : Int) = j := by omega
    have idx : i < (xs ++ [entry]).length := by simp; omega
    have finalLookup := Graph.lookup_tuple (xs ++ [entry]) idx
    rw [key] at finalLookup
    rw [Graph.lookup_ofFn hk, finalLookup, Value.le_integer, Value.sub_integer]
    rw [← Tagged.Policy.ofProp_eq, Booleans.holds_ofProp]
    by_cases inside : i < xs.length
    · rw [ite_eq_left (by omega), List.getElem_append_left inside]
      have sourceLookup := Graph.lookup_tuple xs inside
      rw [key] at sourceLookup
      rw [Value.apply_function _ (Graph.lookup_eq_some.mp sourceLookup)]
    · rw [ite_eq_right (by omega), List.getElem_append_right (by omega)]
      have lastIndex : i - xs.length = 0 := by omega
      have lastKey : j - (xs.length : Int) = 1 := by omega
      simp only [lastIndex, List.getElem_cons_zero, lastKey]
      exact congrArg some (Value.apply_function _ (Graph.lookup_eq_some.mp
        (Graph.lookup_tuple [entry] (i := 0) (by simp))))

section Evaluation
variable (seq : SequencePolicy.{u}) (external : ExternalInterpretation Value.{u} interfaceSignature)
variable (ρ s t : BindingId → Value.{u}) (w : Nat → Value.{u})

local notation "E" => eval policy invalid seq external ρ s t

private theorem eval_list (args : List SourceTerm) :
    Term.evalList (policy.collectionOperations invalid) policy.booleans
      (Sequences.parsedExternal policy seq external) ⟨ρ, s⟩ args w t = args.map (E w) := by
  induction args with
  | nil => rfl
  | cons hd tl ih =>
    simp only [Term.evalList, List.map_cons, ih, eval]

public theorem eval_numeric (unit : Nat) (op : Tagged.NumericPrimitive) (found)
    (args : List SourceTerm) :
    E w (numeric unit op found args) =
      (policy.primitive op).apply (args.map (E w)) := by
  simp only [eval, numeric, Term.eval]
  rw [eval_list]
  exact Sequences.parsedExternal_apply policy seq external found _

private theorem eval_length (slot : Nat) (queue : SourceTerm) (entries : List Value.{u})
    (stable : ∀ n, E (withWitness w slot n) queue = .tuple entries) :
    E w (lengthTerm slot queue) = .integer entries.length := by
  have nats : E w (numeric 0 .naturals (by resolve_numeric) []) = .set SetData.naturals := by
    rw [eval_numeric]
    exact Tagged.Policy.naturals_apply _
  have range (n : Value.{u}) :
      E (withWitness w slot n) (interval (.numeral 1) (.witness slot)) =
        Value.interval policy.numeric (.integer 1) n := by
    rw [interval, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.interval_apply, eval, Term.eval,
      Operations.base, Tagged.Policy.collectionOperations, Tagged.Policy.numeral_eq,
      withWitness, ite_true]
    rfl
  unfold lengthTerm
  change policy.choice.choose (fun n => n.mem (E w (numeric 0 .naturals (by resolve_numeric) [])) ∧
    policy.booleans.holds (policy.booleans.ofProp
      ((E (withWitness w slot n) queue).domain policy.numeric =
        E (withWitness w slot n) (interval (.numeral 1) (.witness slot))))) = _
  simp only [nats, stable, range, Booleans.holds_ofProp]
  exact chooseLength_tuple policy entries

public theorem length_agrees (slot : Nat) (entries : List Value.{u}) (queue : s memQ = .tuple entries) :
    E w (lengthTerm slot (.flexible memQ)) = (s memQ).len seq := by
  rw [eval_length policy invalid seq external ρ s t w slot (.flexible memQ) entries (fun _ => queue), queue,
    Value.len_tuple]

public theorem append_agrees (slot : Nat) (entries : List Value.{u}) (queue : s memQ = .tuple entries) :
    E w (appendTerm slot) =
      (s memQ).append seq (.tuple [w 0, (s buf).apply policy.numeric (w 0)]) := by
  classical
  let entry : Value.{u} := .tuple [w 0, (s buf).apply policy.numeric (w 0)]
  let single : SourceTerm := .tuple rfl [.tuple rfl [.witness 0, .index rfl (.flexible buf) (.witness 0)]]
  have singleton (env : Nat → Value.{u}) : E env single =
      .tuple [.tuple [env 0, (s buf).apply policy.numeric (env 0)]] := rfl
  have bound : E w (interval (.numeral 1) (numeric 1 .add (by resolve_numeric)
      [lengthTerm slot (.flexible memQ), lengthTerm (slot + 1) single])) =
      .set (SetData.intRange 1 ((entries.length : Int) + 1)) := by
    rw [interval, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.interval_apply]
    rw [eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.add_apply]
    rw [eval_length policy invalid seq external ρ s t w slot (.flexible memQ) entries (fun _ => queue)]
    rw [eval_length policy invalid seq external ρ s t w (slot + 1) _ [entry]]
    · change Value.interval policy.numeric (.integer 1)
        (Value.add policy.numeric (.integer entries.length) (.integer 1)) = _
      simp
    · intro n
      rw [singleton]
      simp [withWitness, entry]
  let index := slot + 2
  unfold appendTerm
  change (policy.collectionOperations invalid).function
    (E w (interval (.numeral 1) (numeric 1 .add (by resolve_numeric)
      [lengthTerm slot (.flexible memQ), lengthTerm (slot + 1) single])))
    (fun k => E (withWitness w index k)
      (.ite (numeric 7 .le (by resolve_numeric) [.witness index, lengthTerm (slot + 3) (.flexible memQ)])
        (.index rfl (.flexible memQ) (.witness index))
        (.index rfl single (numeric 2 .sub (by resolve_numeric)
          [.witness index, lengthTerm (slot + 4) (.flexible memQ)])))) = _
  rw [bound, queue, Value.append_tuple]
  -- Only in-domain keys matter to the graph constructor.
  rw [← concat_singleton policy invalid entries entry]
  simp only [Tagged.Policy.collectionOperations, Value.asSet_set]
  apply congrArg Value.function
  apply Graph.ext_of_domain_lookup (by simp)
  intro k hk
  rw [Graph.domain_ofFn] at hk
  rw [Graph.lookup_ofFn hk, Graph.lookup_ofFn hk]
  obtain ⟨j, rfl, _, _⟩ := (SetData.mem_intRange _ _).mp hk
  congr 1
  let env := withWitness w index (.integer j)
  have load : E env (.witness index) = .integer j := by simp [eval, Term.eval, env, withWitness]
  have le : E env (numeric 7 .le (by resolve_numeric) [.witness index, lengthTerm (slot + 3) (.flexible memQ)]) =
      Value.le policy.numeric (.integer j) (.integer entries.length) := by
    rw [eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.le_apply, load,
      eval_length policy invalid seq external ρ s t env (slot + 3) (.flexible memQ) entries (fun _ => queue)]
  have sub : E env (numeric 2 .sub (by resolve_numeric) [.witness index, lengthTerm (slot + 4) (.flexible memQ)]) =
      Value.sub policy.numeric (.integer j) (.integer entries.length) := by
    rw [eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.sub_apply, load,
      eval_length policy invalid seq external ρ s t env (slot + 4) (.flexible memQ) entries (fun _ => queue)]
  unfold eval at ⊢
  rw [Term.eval]
  change (if policy.booleans.IsBoolean (E env _) then
      if policy.booleans.holds (E env _) then E env _ else E env _
    else policy.booleans.invalid .conditional [E env _, E env _, E env _]) = _
  rw [le, Value.le_integer, ← Tagged.Policy.ofProp_eq, ite_eq_left (Booleans.isBoolean_ofProp _ _)]
  change (if policy.booleans.holds (policy.booleans.ofProp (j ≤ entries.length)) then
      (s memQ).apply policy.numeric (E env (.witness index))
    else (E env single).apply policy.numeric (E env _)) = _
  rw [load, queue, singleton, sub]
  simp [env, index, withWitness, entry]

private theorem logic_ofProp (op : Logic) (p q : Prop) :
    op.eval policy.booleans (policy.booleans.ofProp p) (policy.booleans.ofProp q) =
      policy.booleans.ofProp (op.holds p q) := by
  classical
  cases op <;> by_cases hp : p <;> by_cases hq : q <;>
    simp [Logic.eval, Logic.holds, Booleans.IsBoolean, Booleans.ofProp, hp, hq,
      Tagged.Policy.booleans, Value.boolean_injective.eq_iff]

private theorem eval_conjunction (items : List SourceTerm)
    (boolean : ∀ item ∈ items, policy.booleans.IsBoolean (E w item)) :
    (E w (.junction .conjunction items)).isTrue ↔ ∀ item ∈ items, (E w item).isTrue := by
  classical
  let B := policy.booleans
  have booleanValues : ∀ value ∈ items.map (E w), B.IsBoolean value := by
    simpa only [List.forall_mem_map] using boolean
  have allHolds : (∀ value ∈ items.map (E w), B.holds value) ↔ B.falseValue ∉ items.map (E w) := by
    constructor
    · exact fun holds bad => B.not_holds_false (holds _ bad)
    · intro noFalse value present
      rcases booleanValues value present with rfl | rfl
      · exact B.holds_true
      · exact (noFalse present).elim
  change B.holds (E w (.junction .conjunction items)) ↔ _
  simp only [eval, Term.eval, eval_list policy invalid seq external ρ s t w]
  change B.holds (if B.falseValue ∈ items.map (E w) then B.falseValue
    else if ∀ value ∈ items.map (E w), B.IsBoolean value then B.trueValue
    else B.invalid (.junction .conjunction) (items.map (E w))) ↔ ∀ item ∈ items, B.holds (E w item)
  have holds : (∀ item ∈ items, B.holds (E w item)) ↔ B.falseValue ∉ items.map (E w) := by
    simpa only [List.forall_mem_map] using allHolds
  rw [holds, ite_eq_left booleanValues]
  by_cases bad : B.falseValue ∈ items.map (E w)
  · rw [ite_eq_left bad]
    exact iff_of_false B.not_holds_false (fun h => h bad)
  · rw [ite_eq_right bad]
    exact iff_of_true B.holds_true bad

private theorem eval_eq (left right : SourceTerm) :
    E w (.eq false left right) = policy.booleans.ofProp (E w left = E w right) := rfl

private theorem eval_neq (left right : SourceTerm) :
    E w (.eq true left right) = policy.booleans.ofProp (E w left ≠ E w right) := rfl

private theorem eval_ready (op : String) :
    E w (readyRequest op) = policy.booleans.ofProp
      ((s ctl).apply policy.numeric (w 0) = .string "busy" ∧
        ((s buf).apply policy.numeric (w 0)).apply policy.numeric (.string "op") = .string op) := by
  change Logic.and.eval policy.booleans (policy.booleans.ofProp (_ = _)) (policy.booleans.ofProp (_ = _)) = _
  rw [logic_ofProp]
  rfl

private theorem eval_noVal (slot : Nat) :
    E w (noValTerm slot) = noVal policy ρ := by
  change policy.choice.choose (fun v =>
    policy.booleans.holds (policy.booleans.ofProp (¬ (withWitness w slot v slot).mem (ρ val)))) =
    policy.choice.choose (fun v => ¬ v.mem (ρ val))
  congr 1
  funext v
  apply propext
  simp only [withWitness, ite_true, Booleans.holds_ofProp]

private theorem eval_capacity (slot : Nat) (entries : List Value.{u}) (limit : Int)
    (queue : s memQ = .tuple entries) (capacity : ρ qLen = .integer limit) :
    E w (capacityTerm slot) = policy.booleans.ofProp ((entries.length : Int) < limit) := by
  rw [capacityTerm, eval_numeric]
  simp only [List.map_cons, List.map_nil, Tagged.Policy.lt_apply]
  change Value.lt policy.numeric (E w (lengthTerm slot (.flexible memQ))) (ρ qLen) = _
  rw [length_agrees policy invalid seq external ρ s t w slot entries queue, queue, Value.len_tuple]
  rw [capacity, Value.lt, Value.le_integer, Value.isTrue_ofProp, ne_eq,
    Value.integer_injective.eq_iff, ← Tagged.Policy.ofProp_eq]
  have compare : ((entries.length : Int) ≤ limit ∧ (entries.length : Int) ≠ limit) ↔
      (entries.length : Int) < limit := by omega
  rw [propext compare]

private theorem eval_assignment (body : Site) (index : Nat) (id : BindingId) (rhs : SourceTerm) :
    E w (assignment body index id rhs) = policy.booleans.ofProp (t id = E w rhs) := rfl

private theorem eval_frame (body : Site) (index : Nat) (ids : List BindingId) :
    E w (frame body index ids) = policy.booleans.ofProp (ids.map t = ids.map s) := by
  simp only [frame, eval, Term.eval, Bool.false_eq_true, ite_false, Operations.collection, cast_eq]
  rw [eval_list policy invalid seq external ρ t t w, eval_list policy invalid seq external ρ s t w]
  simp only [List.map_map, Tagged.Policy.collectionOperations, Value.tuple_injective.eq_iff]
  rfl

private theorem eval_update (root key value : SourceTerm) (oldSlot : Nat)
    (stable : E (withWitness w oldSlot ((E w root).apply policy.numeric (E w key))) value = E w value) :
    E w (updateTerm root key value oldSlot) = (E w root).update policy.numeric (E w key) (E w value) := by
  change (E w root).update policy.numeric (E w key)
    (E (withWitness w oldSlot ((E w root).apply policy.numeric (E w key))) value) = _
  rw [stable]

private theorem eval_writeCache (site : Site) :
    E w (writeCacheTerm site) = writeCache policy invalid ρ s (w 0) ((s buf).apply policy.numeric (w 0)) := by
  classical
  unfold writeCacheTerm writeCache
  simp only [eval, Term.eval, Operations.collection, cast_eq]
  congr 1
  funext q
  let env := withWitness w 17 q
  let line := Term.index (signature := Signature) rfl (.flexible cache) (.witness 17)
  have eLine : E env line = (s cache).apply policy.numeric q := by
    change (s cache).apply policy.numeric (withWitness w 17 q 17) = _
    simp [withWitness]
  have eP : E env processor = w 0 := rfl
  have eQ : E env (.witness 17) = q := by simp [eval, Term.eval, env, withWitness]
  have eField (name : String) : E env (field name) =
      ((s buf).apply policy.numeric (w 0)).apply policy.numeric (.string name) := rfl
  have eCached : E env (.index rfl line (field "adr")) =
      ((s cache).apply policy.numeric q).apply policy.numeric
        (((s buf).apply policy.numeric (w 0)).apply policy.numeric (.string "adr")) := by
    change (E env line).apply policy.numeric (E env (field "adr")) = _
    rw [eLine, eField]
  let condition : SourceTerm := .logic .or (.eq false processor (.witness 17))
    (.eq true (.index rfl line (field "adr")) (noValTerm 18))
  have guard : E env condition =
      policy.booleans.ofProp (w 0 = q ∨
        ((s cache).apply policy.numeric q).apply policy.numeric
          (((s buf).apply policy.numeric (w 0)).apply policy.numeric (.string "adr")) ≠ noVal policy ρ) := by
    change Logic.or.eval policy.booleans (E env (.eq false processor (.witness 17)))
      (E env (.eq true (.index rfl line (field "adr")) (noValTerm 18))) = _
    rw [eval_eq, eval_neq, eP, eQ, eCached, eval_noVal, logic_ofProp]
    rfl
  let updated := updateTerm line (field "adr") (field "val") 19
  change (if policy.booleans.IsBoolean (E env condition) then
      if policy.booleans.holds (E env condition) then E env updated else E env line
    else policy.booleans.invalid .conditional [E env condition, E env updated, E env line]) = _
  have replacement := eval_update policy invalid seq external ρ s t env line (field "adr") (field "val") 19 rfl
  change E env updated = _ at replacement
  rw [guard, ite_eq_left (Booleans.isBoolean_ofProp _ _), Booleans.holds_ofProp,
    replacement, eLine, eField, eField]
  split <;> simp_all

private theorem isTrue_ofProp (p : Prop) : (policy.booleans.ofProp p).isTrue ↔ p :=
  policy.booleans.holds_ofProp p

private theorem eval_update_ctl (status : String) (slot : Nat) :
    E w (updateTerm (.flexible ctl) processor (.string rfl status) slot) =
      (s ctl).update policy.numeric (w 0) (.string status) := rfl

private theorem eval_update_buf :
    E w (updateTerm (.flexible buf) processor (noValTerm 26) 25) =
      (s buf).update policy.numeric (w 0) (noVal policy ρ) := by
  change (s buf).update policy.numeric (w 0) (E (withWitness w 25 _) (noValTerm 26)) = _
  rw [eval_noVal]

private theorem forall_empty (predicate : SourceTerm → Prop) :
    (∀ item ∈ ([] : List SourceTerm), predicate item) ↔ True :=
  ⟨fun _ => trivial, fun _ => List.forall_mem_nil predicate⟩

public theorem rdMiss_denotation (p : Value.{u}) (entries : List Value.{u}) (limit : Int)
    (queue : s memQ = .tuple entries) (capacity : ρ qLen = .integer limit) :
    (E (withWitness w 0 p) rdMissTerm).isTrue ↔ rdMissStep policy seq ρ s t p entries limit := by
  unfold rdMissTerm
  rw [eval_conjunction]
  · simp only [List.forall_mem_cons, forall_empty, and_true,
      eval_ready, eval_eq, eval_noVal, eval_capacity policy invalid seq external ρ s t _ _ _ _ queue capacity,
      eval_assignment, eval_frame, append_agrees policy invalid seq external ρ s t _ _ _ queue,
      eval_update_ctl, isTrue_ofProp,
      List.map_cons, List.map_nil, List.cons.injEq, and_assoc]
    rfl
  · simp only [List.forall_mem_cons, forall_empty, and_true,
      eval_ready, eval_eq, eval_capacity policy invalid seq external ρ s t _ _ _ _ queue capacity,
      eval_assignment, eval_frame, Booleans.isBoolean_ofProp]

public theorem doWr_denotation (p : Value.{u}) (entries : List Value.{u}) (limit : Int)
    (queue : s memQ = .tuple entries) (capacity : ρ qLen = .integer limit) :
    (E (withWitness w 0 p) doWrTerm).isTrue ↔ doWrStep policy invalid seq ρ s t p entries limit := by
  unfold doWrTerm
  rw [eval_conjunction]
  · simp only [List.forall_mem_cons, forall_empty, and_true,
      eval_ready, eval_capacity policy invalid seq external ρ s t _ _ _ _ queue capacity,
      eval_assignment, eval_frame, eval_writeCache, append_agrees policy invalid seq external ρ s t _ _ _ queue,
      eval_update_buf, eval_update_ctl, isTrue_ofProp,
      List.map_cons, List.map_nil, List.cons.injEq, and_assoc]
    rfl
  · simp only [List.forall_mem_cons, forall_empty, and_true,
      eval_ready, eval_capacity policy invalid seq external ρ s t _ _ _ _ queue capacity,
      eval_assignment, eval_frame, Booleans.isBoolean_ofProp]

end Evaluation

end Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache.EnqueueProofs
