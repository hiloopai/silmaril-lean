module

public import Silmaril.Dwarf.Bindings.Trace.Defs
import Silmaril.Dwarf.Bindings.Inline.Thms
import Silmaril.Dwarf.Line.Thms
import Silmaril.Proofs.Dwarf.Bindings.Result

public section
namespace Silmaril.Proofs.Dwarf.Bindings.Trace
open Silmaril.Dwarf Silmaril.Dwarf.Bindings Silmaril.Dwarf.Bindings.Trace
open Silmaril.Proofs.Dwarf.Bindings.Result

variable {i : Input} {t : Line.Table} {rows : List Binding} {key : Key} {x : Sample}

theorem table_sound (ok : table i = .ok t) :
    Bound i ∧ Compatible i t ∧ ∃ start rest, i.line.sections .line = some start.data ∧
      start.pos = i.stmtList ∧ start.limit = start.data.size ∧ Line.Encodes i.line start t rest := by
  simp only [table, bind_ok, mapError_ok, ite_ok, pure_ok, throw, reduceCtorEq,
    false_and, exists_false, and_false, false_or, or_false] at ok
  obtain ⟨_, bound, _, _, ht, compat, rfl⟩ := ok
  obtain ⟨c, rest, data, pos, limit, _, enc⟩ := (Line.decodeAt_iff ..).mp ht
  exact ⟨bound, compat, c, rest, data, pos, limit, enc⟩

private theorem call_point {id : DieId} {point : Point}
    (ok : validatePoint i.cat i.profile (.call id) i.policy (files i t)
      point.column.isSome (.ok point) = .ok ()) : CallTrue i t id point := by
  obtain ⟨a, c, p, dest, _, _, coords, den, anchor, eq⟩ := validatePoint_sound ok
  cases eq
  have same : a.owner.header.id = i.unit := by
    obtain ⟨n, _, _, file⟩ := den.1
    apply Classical.byContradiction
    intro h
    simp [files, h] at file
  exact ⟨a, c, dest, same, coords, anchor, same ▸ den⟩

theorem checkCalls_sound {ids : List DieId} {points : List Point}
    (ok : checkCalls i t ids points = .ok ()) :
    ids.length = points.length ∧ ∀ pair ∈ ids.zip points, CallTrue i t pair.1 pair.2 := by
  induction ids generalizing points with
  | nil => cases points <;> first | cases ok; simp | cases ok
  | cons id ids ih =>
    cases points with
    | nil => cases ok
    | cons pt ps =>
      obtain ⟨_, here, rest⟩ := (bind_ok ..).mp ok
      obtain ⟨len, all⟩ := ih rest
      refine ⟨by simp [len], ?_⟩
      intro pair hp
      rcases List.mem_cons.mp hp with rfl | mem
      · exact call_point here
      · exact all pair mem

theorem checkLine_sound (ok : checkLine t x = .ok ()) : LineTrue t x := by
  unfold checkLine at ok
  split at ok
  · contradiction
  · contradiction
  next a found =>
    split at ok
    · contradiction
    next nonzero =>
      split at ok
      next eq =>
        have row : a ∈ Line.lookup t.matrix.entries ⟨x.pc, 0⟩ := by
          unfold Line.Table.lookup at found
          split at found
          · simp [Option.some.inj found]
          · contradiction
        obtain ⟨adjacent, covers⟩ := (Line.mem_lookup ..).mp row
        exact ⟨a, found, adjacent, covers, eq.1, eq.2, eq.2 ▸ nonzero⟩
      next => contradiction
  next => contradiction

theorem check_sound (all : Inline.Complete i.cat i.profile i.sections.tables i.pin i.scopes rows)
    (ok : check i rows t key x = .ok ()) : At i rows t key x := by
  simp only [check, bind_ok, mapError_ok, ite_ok, throw, reduceCtorEq, false_and,
    exists_false, and_false, false_or, Decidable.not_not] at ok
  obtain ⟨pc, size, b, hb, _, line, _, ancestry, obs, he, layout, localOk⟩ := ok
  obtain ⟨_, eq, _, selected⟩ := (lookup_iff ..).mp hb
  cases eq
  obtain ⟨_, b', v, ls, eq, _, unique, active, ag, read, actual⟩ :=
    (validateLocal_iff ..).mp localOk
  cases eq
  rw [← pc] at unique active
  have same : b' = b := selected.2.2 b' unique.1 unique.2.1
  subst b'
  have value := Except.ok.inj (he.symm.trans ag)
  subst obs
  obtain ⟨a, _, _, path, _⟩ := (all.objects b selected.1).2
  obtain ⟨len, points⟩ := checkCalls_sound ancestry
  have hl : v.layout.isSome := by cases hl : v.layout <;> simp_all [Binding.observe]
  exact ⟨pc, size, checkLine_sound line, b, v, ls, selected, (Inline.active_iff path _).mp active,
    len, points, ag, hl, read, actual⟩

private theorem walk_all {n : Nat} {xs : List Sample}
    (all : Inline.Complete i.cat i.profile i.sections.tables i.pin i.scopes rows)
    (ok : walk i rows t key n xs = .ok ()) : ∀ x ∈ xs, At i rows t key x := by
  induction xs generalizing n with
  | nil => simp
  | cons head tail ih =>
    simp only [walk, bind_ok, mapError_ok] at ok
    obtain ⟨_, here, rest⟩ := ok
    exact List.forall_mem_cons.mpr ⟨check_sound all here, ih rest⟩

theorem validate_sound {xs : List Sample} (ok : Trace.validate i key xs = .ok ()) :
    Trace.Correct i key xs := by
  simp only [Trace.validate, bind_ok, mapError_ok, ite_ok, throw, reduceCtorEq, false_and,
    exists_false, and_false, false_or] at ok
  obtain ⟨nonempty, rows, hr, t, ht, each⟩ := ok
  obtain ⟨bound, compatible, start, rest, data, pos, limit, enc⟩ := table_sound ht
  have complete := Inline.collect_complete hr
  exact ⟨by simpa using nonempty, bound, rows, t, start, rest, complete, compatible,
    data, pos, limit, enc, walk_all complete each⟩

private theorem walk_fault {xs : List Sample} {n index pc : Nat} {reason : CheckError}
    (err : walk i rows t key n xs = .error (.sample index pc reason)) :
    ∃ before x after, xs = before ++ x :: after ∧ index = n + before.length ∧
      pc = x.pc ∧ check i rows t key x = .error reason ∧
      ∀ a ∈ before, check i rows t key a = .ok () := by
  induction xs generalizing n with
  | nil => cases err
  | cons head tail ih =>
    cases h : check i rows t key head with
    | error failed =>
      simp [walk, h, Except.mapError, bind, Except.bind] at err
      obtain ⟨rfl, rfl, rfl⟩ := err
      exact ⟨[], head, tail, rfl, rfl, rfl, h, by simp⟩
    | ok value =>
      cases value
      simp only [walk, h, Except.mapError, bind, Except.bind] at err
      obtain ⟨bs, x, as, order, pos, addr, fault, good⟩ := ih err
      exact ⟨head :: bs, x, as, by simp [order], by simp only [List.length_cons]; omega,
        addr, fault, List.forall_mem_cons.mpr ⟨h, good⟩⟩

theorem first_failure {xs : List Sample} {index pc : Nat} {reason : CheckError}
    (err : Trace.validate i key xs = .error (.sample index pc reason)) :
    ∃ bs tab before x after, Inline.Complete i.cat i.profile i.sections.tables i.pin i.scopes bs ∧
      table i = .ok tab ∧ xs = before ++ x :: after ∧ index = before.length ∧ pc = x.pc ∧
      check i bs tab key x = .error reason ∧ ∀ a ∈ before, At i bs tab key a := by
  unfold Trace.validate at err
  split at err
  · change Except.error (Error.setup .incomplete) = Except.error (Error.sample index pc reason) at err
    cases err
  cases h : Inline.collect i.cat i.profile i.sections.tables i.pin i.scopes with
  | error _ => simp [h, Except.mapError, bind, Except.bind] at err
  | ok bs =>
    cases ht : table i with
    | error _ => simp [h, ht, Except.mapError, bind, Except.bind] at err
    | ok tab =>
      simp only [h, ht, Except.mapError, bind, Except.bind] at err
      obtain ⟨before, x, after, order, pos, addr, fault, good⟩ := walk_fault err
      have complete := Inline.collect_complete h
      exact ⟨bs, tab, before, x, after, complete, rfl, order, by simpa using pos, addr, fault,
        fun a ha => check_sound complete (good a ha)⟩

end Silmaril.Proofs.Dwarf.Bindings.Trace
end
