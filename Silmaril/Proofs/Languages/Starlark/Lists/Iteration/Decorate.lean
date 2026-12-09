module

public import Silmaril.Languages.Starlark.Lists.Iteration.Decorate.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Iteration.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.Iteration

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration

variable {calls : Value → State → Outcome Value → Prop} {callback : Value → Meaning Value}

private theorem decorate_eq (sound : ∀ v s o, calls v s o → callback v s = o)
    {items : List Value} {s : State} {out : Outcome (List (Value × Value))}
    (ran : Decorates calls items s out) : decorate callback items s = out := by
  induction ran with
  | empty => rfl
  | keyError failed => simp only [decorate, sound _ _ _ failed, bind, EStateM.bind]
  | tailError called _ ih | both called _ ih =>
    simp only [decorate, sound _ _ _ called, bind, EStateM.bind, ih, pure, EStateM.pure]

private theorem decorates_run (complete : ∀ v s, calls v s (callback v s))
    (items : List Value) (s : State) : Decorates calls items s (decorate callback items s) := by
  induction items generalizing s with
  | nil => exact .empty
  | cons item rest ih =>
    simp only [decorate, bind, EStateM.bind]
    cases h : callback item s with
    | error => exact .keyError (h ▸ complete item s)
    | ok key next =>
      dsimp only
      cases tail : decorate callback rest next with
      | error => exact .tailError (h ▸ complete item s) (tail ▸ ih next)
      | ok => exact .both (h ▸ complete item s) (tail ▸ ih next)

theorem decorates_iff (agree : ∀ v s o, calls v s o ↔ callback v s = o)
    (items : List Value) (s : State) (out : Outcome (List (Value × Value))) :
    Decorates calls items s out ↔ decorate callback items s = out :=
  ⟨decorate_eq fun v s o => (agree v s o).mp,
    fun h => h ▸ decorates_run (fun v s => (agree v s _).mpr rfl) items s⟩

theorem decorates_items {items : List Value} {s reached : State} {pairs : List (Value × Value)}
    (ran : Decorates calls items s (.ok pairs reached)) : pairs.map Prod.fst = items := by
  generalize eq : (EStateM.Result.ok pairs reached : Outcome (List (Value × Value))) = out at ran
  induction ran generalizing pairs reached with
  | empty => cases eq; rfl
  | keyError | tailError => cases eq
  | both _ _ ih => cases eq; simp only [List.map_cons, ih rfl]

theorem decorates_failure_prefix {items : List Value} {s reached : State} {error : Error}
    (ran : Decorates calls items s (.error error reached)) :
    ∃ prefixItems item suffix pairs before, items = prefixItems ++ item :: suffix ∧
      Decorates calls prefixItems s (.ok pairs before) ∧ calls item before (.error error reached) := by
  generalize eq : (EStateM.Result.error error reached : Outcome (List (Value × Value))) = out at ran
  induction ran generalizing error reached with
  | empty | both => cases eq
  | keyError failed =>
    cases eq
    exact ⟨[], _, _, [], _, rfl, .empty, failed⟩
  | @tailError item key rest s next final fault called _ ih =>
    cases eq
    obtain ⟨done, failedItem, suffix, pairs, before, split, completed, failed⟩ := ih rfl
    exact ⟨item :: done, failedItem, suffix, (item, key) :: pairs, before,
      congrArg (item :: ·) split, .both called completed, failed⟩

variable {α : Type} {uses : List Value → State → Outcome α → Prop} {use : List Value → Meaning α}

private theorem withCollected_eq (sound : ∀ v s o, uses v s o → use v s = o)
    {limit : Nat} {cutoff : Nat → Error} {source : Value} {s : State} {out : Outcome α}
    (ran : WithCollected limit cutoff source uses s out) : withCollected limit cutoff source use s = out := by
  cases ran with
  | acquireError failed => simp only [withCollected, failed, bind, EStateM.bind]
  | tooLong acquired tooLong =>
    simp only [withCollected, acquired, bind, EStateM.bind, ite_eq_right (Nat.not_le.mpr tooLong)]
    rfl
  | reached acquired fits collected ran =>
    simp only [withCollected, acquired, bind, EStateM.bind, ite_eq_left fits,
      (cursorCollects_iff_collect _ _).mp collected, sound _ _ _ ran]

private theorem withCollected_run (complete : ∀ v s, uses v s (use v s))
    (limit : Nat) (cutoff : Nat → Error) (source : Value) (s : State) :
    WithCollected limit cutoff source uses s (withCollected limit cutoff source use s) := by
  simp only [withCollected, bind, EStateM.bind]
  cases acquired : acquireIterator source s with
  | error => exact .acquireError acquired
  | ok pair next =>
    obtain ⟨guard, cursor⟩ := pair
    dsimp only
    split
    · exact .reached acquired (by assumption) ((cursorCollects_iff_collect _ _).mpr rfl) (complete _ _)
    · exact .tooLong acquired (Nat.lt_of_not_ge (by assumption))

theorem withCollected_iff (agree : ∀ v s o, uses v s o ↔ use v s = o)
    (limit : Nat) (cutoff : Nat → Error) (source : Value) (s : State) (out : Outcome α) :
    WithCollected limit cutoff source uses s out ↔ withCollected limit cutoff source use s = out :=
  ⟨withCollected_eq fun v s o => (agree v s o).mp,
    fun h => h ▸ withCollected_run (fun v s => (agree v s _).mpr rfl) limit cutoff source s⟩

end Silmaril.Proofs.Languages.Starlark.Lists.Iteration
