module

public import Silmaril.Languages.Starlark.Lists.StableSort.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.StableSort

open Silmaril.Languages.Starlark.Lists.StableSort

variable {α ε : Type} {test : α → α → Except ε Bool → Prop} {before : α → α → Except ε Bool}

theorem insert_iff (agrees : ∀ a b out, test a b out ↔ before a b = out)
    (value : α) (reversed : List α) (last : Option ε) (out : List α × Option ε) :
    Inserts test value reversed last out ↔ insertRight before value reversed last = out := by
  constructor
  · intro ran
    induction ran with
    | first => rfl
    | stay h | fault h => simp [insertRight, (agrees ..).mp h]
    | exchange h _ ih => simp [insertRight, (agrees ..).mp h, ih]
  · rintro rfl
    induction reversed with
    | nil => exact .first _
    | cons prev rest ih =>
      cases h : before value prev with
      | error => simpa [insertRight, h] using (Inserts.fault (rest := rest) (last := last) ((agrees ..).mpr h))
      | ok flag =>
        cases flag with
        | false => simpa [insertRight, h] using (Inserts.stay (rest := rest) (last := last) ((agrees ..).mpr h))
        | true =>
          cases placed : insertRight before value rest last with
          | mk values newest =>
            rw [placed] at ih
            simpa [insertRight, h, placed] using Inserts.exchange ((agrees ..).mpr h) ih

theorem runs_iff (agrees : ∀ a b out, test a b out ↔ before a b = out)
    (values reversed : List α) (last : Option ε) (out : List α × Option ε) :
    Runs test values reversed last out ↔ run before values reversed last = out := by
  constructor
  · intro ran
    induction ran with
    | done => rfl
    | next head _ ih => simp [run, (insert_iff agrees ..).mp head, ih]
  · rintro rfl
    induction values generalizing reversed last with
    | nil => exact .done _ _
    | cons value rest ih =>
      cases placed : insertRight before value reversed last with
      | mk values fault =>
        simpa [run, placed] using Runs.next ((insert_iff agrees ..).mpr placed) (ih values fault)

private theorem insert_perm {value : α} {reversed : List α} {last : Option ε} {out : List α × Option ε}
    (ran : Inserts test value reversed last out) : out.1.Perm (value :: reversed) := by
  induction ran with
  | first | stay | fault => exact .refl _
  | exchange _ _ ih => exact (List.Perm.cons _ ih).trans (List.Perm.swap ..)

theorem runs_perm {values reversed : List α} {last : Option ε} {out : List α × Option ε}
    (ran : Runs test values reversed last out) : out.1.Perm (reversed.reverse ++ values) := by
  induction ran with
  | done => simp
  | @next value rest reversed placed _ _ _ inserted _ ih =>
    have perm : placed.reverse.Perm (value :: reversed).reverse :=
      (List.reverse_perm _).trans ((insert_perm inserted).trans (List.reverse_perm _).symm)
    exact ih.trans (by simpa [List.reverse_cons, List.append_assoc] using perm.append_right rest)

private theorem insert_ties (keep : α → Bool) (notStrict : ∀ a b, keep a = true → keep b = true → ¬ test a b (.ok true))
    {value : α} {reversed : List α} {last : Option ε} {out : List α × Option ε}
    (ran : Inserts test value reversed last out) : out.1.filter keep = (value :: reversed).filter keep := by
  induction ran with
  | first | stay | fault => rfl
  | @exchange prev rest placed _ _ lt _ ih =>
    change (prev :: placed).filter keep = (value :: prev :: rest).filter keep
    simp only [List.filter_cons, ih]
    cases a : keep value <;> cases b : keep prev <;> simp_all

theorem runs_ties (keep : α → Bool) (notStrict : ∀ a b, keep a = true → keep b = true → ¬ test a b (.ok true))
    {values reversed : List α} {last : Option ε} {out : List α × Option ε}
    (ran : Runs test values reversed last out) : out.1.filter keep = (reversed.reverse ++ values).filter keep := by
  induction ran with
  | done => simp
  | @next value _ _ _ _ _ _ inserted _ ih =>
    rw [ih, List.filter_append, List.filter_reverse, insert_ties keep notStrict inserted]
    cases h : keep value <;> simp [h, List.filter_reverse, List.filter_append, List.append_assoc]

private theorem ordered_after {r : α → α → Prop} (trans : ∀ a b c, r a b → r b c → r a c)
    {value prev : α} {rest : List α} (h : r value prev) (ordered : (prev :: rest).Pairwise r) :
    (value :: prev :: rest).Pairwise r := by
  refine .cons ?_ ordered
  intro x member
  rcases List.mem_cons.mp member with rfl | tail
  · exact h
  · exact trans _ _ _ h ((List.pairwise_cons.mp ordered).1 _ tail)

private theorem insert_order
    (functional : ∀ a b r s, test a b r → test a b s → r = s)
    (trans : ∀ a b c, ¬ test a b (.ok true) → ¬ test b c (.ok true) → ¬ test a c (.ok true))
    (asymm : ∀ a b, test a b (.ok true) → ¬ test b a (.ok true))
    {value : α} {reversed : List α} {last : Option ε} {out : List α × Option ε}
    (ran : Inserts test value reversed last out) :
    reversed.Pairwise (fun a b => ¬ test a b (.ok true)) → out.1.Pairwise (fun a b => ¬ test a b (.ok true)) := by
  induction ran with
  | first => simp
  | stay read | fault read =>
    intro ordered
    apply ordered_after trans _ ordered
    intro crossed
    cases functional _ _ _ _ read crossed
  | exchange crossed inserted ih =>
    intro ordered
    have ⟨head, tail⟩ := List.pairwise_cons.mp ordered
    refine .cons ?_ (ih tail)
    intro x member
    rcases List.mem_cons.mp ((insert_perm inserted).mem_iff.mp member) with rfl | old
    · exact asymm _ _ crossed
    · exact head _ old

theorem runs_order
    (functional : ∀ a b r s, test a b r → test a b s → r = s)
    (trans : ∀ a b c, ¬ test a b (.ok true) → ¬ test b c (.ok true) → ¬ test a c (.ok true))
    (asymm : ∀ a b, test a b (.ok true) → ¬ test b a (.ok true))
    {values reversed : List α} {last : Option ε} {out : List α × Option ε}
    (ran : Runs test values reversed last out) :
    reversed.Pairwise (fun a b => ¬ test a b (.ok true)) → out.1.Pairwise (fun a b => ¬ test b a (.ok true)) := by
  induction ran with
  | done => exact List.pairwise_reverse.mpr
  | next inserted _ ih => exact fun ordered => ih (insert_order functional trans asymm inserted ordered)

end Silmaril.Proofs.Languages.Starlark.Lists.StableSort
