module

public import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Key.Operational.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Thms
import Silmaril.Languages.Starlark.Lists.StableSort.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Decorate.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration

private theorem runsKeys (reverse : Bool) (pairs : List (Value × Value)) (s : State)
    (sorted : List (Value × Value)) (last : Option Error) :
    StableSort.Runs (KeyBefore s.heap reverse) pairs [] none (sorted, last) ↔
      StableSort.sort (fun a b => sortedBefore s.heap reverse a.2 b.2) pairs = (sorted, last) :=
  StableSort.runs_iff (fun a b => sortedBefore_iff s.heap reverse a.2 b.2) pairs [] none _

theorem sortsDecorated_iff (reverse : Bool) (pairs : List (Value × Value)) (s : State) (out : Outcome Value) :
    SortsDecorated reverse pairs s out ↔ sortDecorated reverse pairs s = out := by
  constructor
  · intro ran
    cases ran with
    | comparisonError h | success h => simp only [sortDecorated, (runsKeys ..).mp h]
  · intro eq
    subst out
    unfold sortDecorated
    split
    · rename_i sorted error h
      exact .comparisonError ((runsKeys reverse pairs s sorted (some error)).mpr h)
    · rename_i sorted h
      exact .success ((runsKeys reverse pairs s sorted none).mpr h)

theorem sortsKeyItems_iff {callback : Value → Meaning Value} {calls : Value → State → Outcome Value → Prop}
    (agree : ∀ v s o, calls v s o ↔ callback v s = o)
    (reverse : Bool) (items : List Value) (s : State) (out : Outcome Value) :
    SortsKeyItems calls reverse items s out ↔ sortedKeyItems callback reverse items s = out := by
  have decor := decorates_iff agree items s
  constructor
  · intro ran
    cases ran with
    | keyError failed => simp only [sortedKeyItems, (decor _).mp failed, bind, EStateM.bind]
    | sorted done order => simp only [sortedKeyItems, (decor _).mp done, bind, EStateM.bind, (sortsDecorated_iff ..).mp order]
  · intro eq
    subst out
    simp only [sortedKeyItems, bind, EStateM.bind]
    cases h : decorate callback items s with
    | error => exact .keyError ((decor _).mpr h)
    | ok => exact .sorted ((decor _).mpr h) ((sortsDecorated_iff ..).mpr rfl)

theorem sortsKeyAt_iff {callback : Value → Meaning Value} {calls : Value → State → Outcome Value → Prop}
    (agree : ∀ v s o, calls v s o ↔ callback v s = o) (source : Value) (reverse : Bool)
    (s : State) (out : Outcome Value) :
    SortsKeyAt calls source reverse s out ↔ sortedKeyAt callback source reverse s = out := by
  cases setup : sortRuneSource source <;> simp only [SortsKeyAt, sortedKeyAt, setup]
  · exact withCollected_iff (sortsKeyItems_iff agree reverse) _ _ _ _ _
  · exact withSortRunes_iff (sortsKeyItems_iff agree reverse) _ _ _

theorem sortsKeyAt_mono {calls runs : Value → State → Outcome Value → Prop}
    (lift : ∀ v s o, calls v s o → runs v s o) {source : Value} {reverse : Bool} {s : State} {out : Outcome Value}
    (ran : SortsKeyAt calls source reverse s out) : SortsKeyAt runs source reverse s out := by
  have decor {items : List Value} {s : State} {o : Outcome (List (Value × Value))}
      (h : Decorates calls items s o) : Decorates runs items s o := by
    induction h with
    | empty => exact .empty
    | keyError failed => exact .keyError (lift _ _ _ failed)
    | tailError called _ ih => exact .tailError (lift _ _ _ called) ih
    | both called _ ih => exact .both (lift _ _ _ called) ih
  have items {xs : List Value} {state : State} {o : Outcome Value}
      (run : SortsKeyItems calls reverse xs state o) : SortsKeyItems runs reverse xs state o := by
    cases run with
    | keyError failed => exact .keyError (decor failed)
    | sorted done order => exact .sorted (decor done) order
  cases setup : sortRuneSource source <;> simp only [SortsKeyAt, setup] at ran ⊢
  · cases ran with
    | acquireError failed => exact .acquireError failed
    | tooLong acquired long => exact .tooLong acquired long
    | reached acquired fits collected run => exact .reached acquired fits collected (items run)
  · cases ran with
    | cutoff read live => exact .cutoff read live
    | reached read ended run => exact .reached read ended (items run)

theorem sortedKey_iterators (callback : Value → Meaning Value) (source : Value) (reverse : Bool) (s : State) :
    (finishState (sortedKeyAt callback source reverse s)).iterators = s.iterators := by
  cases setup : sortRuneSource source <;> simp only [sortedKeyAt, setup]
  · simp only [withCollected, bind, EStateM.bind]
    have same := acquireIterator_finishState source s
    cases h : acquireIterator source s with
    | error => simpa only [h, finishState] using congrArg State.iterators same
    | ok pair next =>
      rw [h] at same
      obtain ⟨guard, cursor⟩ := pair
      change next = s at same
      subst next
      dsimp only
      generalize (if cursor.remaining ≤ sortedLimit then
        sortedKeyItems callback reverse cursor.collect else throw (.sortedWorkLimit cursor.remaining))
          (enterIterator s guard) = out
      cases out <;> rfl
  · exact withSortRunes_iterators _ _ _

theorem sortedKey_cutoff (callback : Value → Meaning Value) (source : Value) (reverse : Bool)
    (s : State) (guard : Option Address) (cursor : Cursor)
    (acquired : acquireIterator source s = .ok (guard, cursor) s) (long : sortedLimit < cursor.remaining) :
    sortedKeyAt callback source reverse s = .error (.sortedWorkLimit cursor.remaining) s := by
  have counted : sortRuneSource source = none := by
    cases source <;> first | rfl | contradiction
  simp only [sortedKeyAt, counted, withCollected, bind, EStateM.bind, acquired, ite_eq_right (Nat.not_le.mpr long)]
  cases guard <;> rfl

theorem decorated_ties {heap : Heap} {reverse : Bool} {pairs ordered : List (Value × Value)}
    (keep : Value → Bool)
    (noLess : ∀ a b, keep a = true → keep b = true → ¬ SortedBefore heap false a b (.ok true))
    (run : StableSort.Runs (KeyBefore heap reverse) pairs [] none (ordered, none)) :
    ((ordered.filter (keep ∘ Prod.snd)).map Prod.fst) = ((pairs.filter (keep ∘ Prod.snd)).map Prod.fst) := by
  have ties := StableSort.runs_ties (keep ∘ Prod.snd) (test := KeyBefore heap reverse) (fun a b ha hb => by
    cases reverse
    · exact noLess _ _ ha hb
    · exact noLess _ _ hb ha) run
  simpa only [List.reverse_nil, List.nil_append] using congrArg (List.map Prod.fst) ties

theorem sortsKeyItems_layout {calls : Value → State → Outcome Value → Prop} {reverse : Bool}
    {items : List Value} {s final : State} {value : Value}
    (run : SortsKeyItems calls reverse items s (.ok value final)) :
    ∃ pairs reached sorted,
      Decorates calls items s (.ok pairs reached) ∧ pairs.map Prod.fst = items ∧
      StableSort.Runs (KeyBefore reached.heap reverse) pairs [] none (sorted, none) ∧
      (sorted.map Prod.fst).Perm items ∧ value = .list reached.heap.size ∧
      final.heap = reached.heap.push ⟨.list (sorted.map Prod.fst), false⟩ := by
  cases run with
  | sorted decorated ran =>
    cases ran with
    | success order =>
      have itemsEq := decorates_items decorated
      have same := (StableSort.runs_perm order).map Prod.fst
      simp only [List.reverse_nil, List.nil_append, itemsEq] at same
      exact ⟨_, _, _, decorated, itemsEq, order, same, rfl, rfl⟩

theorem sortsKeyItems_error {calls : Value → State → Outcome Value → Prop} {reverse : Bool}
    {items : List Value} {s reached : State} {error : Error}
    (run : SortsKeyItems calls reverse items s (.error error reached)) :
    Decorates calls items s (.error error reached) ∨
      ∃ pairs sorted, Decorates calls items s (.ok pairs reached) ∧
        StableSort.Runs (KeyBefore reached.heap reverse) pairs [] none (sorted, some error) := by
  cases run with
  | keyError failed => exact .inl failed
  | sorted decorated ran => cases ran with | comparisonError order => exact .inr ⟨_, _, decorated, order⟩

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
