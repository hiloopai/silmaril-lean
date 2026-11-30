module

import Silmaril.Semantics.Rust.RustBelt.Operational.Iris.Thms
import Silmaril.Semantics.Rust.RustBelt.Operational.Thms
import Init.Omega

namespace Silmaril.Semantics.Rust.RustBelt.Operational

private def base : Location := ⟨0, -2⟩
private def payload : Literal := .int 42
private def cells (readers : Nat) : Heap := Heap.empty.set base ⟨.rst readers, payload⟩

private theorem overwrite (n m : Nat) :
    (cells n).set base ⟨.rst m, payload⟩ = cells m := by
  funext l
  by_cases h : l = base <;> simp [cells, Heap.set, h]

private inductive Reader where
  | start
  | holding
  | done

private def Reader.expr : Reader → Expr
  | .start => .read .na1 base
  | .holding => .read .na2 base
  | .done => .value payload

private def Reader.count : Reader → Nat
  | .holding => 1
  | _ => 0

private def Reader.advance : Reader → Reader
  | .start => .holding
  | _ => .done

private def readerConfig (left right : Reader) : Config :=
  ([left.expr, right.expr], cells (left.count + right.count))

private theorem reader_not_stuck (r : Reader) (others : Nat) :
    NotStuck r.expr (cells (r.count + others)) := by
  cases r with
  | start => exact .inr ⟨_, _, [], .readNa1 (n := others) (v := payload)
      (by simp [Reader.count, cells, Heap.set])⟩
  | holding =>
    exact .inr ⟨_, _, [], .readNa2 (n := others) (v := payload)
      (by simp [Reader.count, Nat.add_comm, cells, Heap.set])⟩
  | done => exact .inl rfl

private theorem reader_step {r : Reader} {others : Nat} {e : Expr} {heap : Heap} {children}
    (step : HeadStep r.expr (cells (r.count + others)) e heap children) :
    e = r.advance.expr ∧ heap = cells (r.advance.count + others) ∧ children = [] := by
  cases r with
  | start =>
    cases step with
    | readNa1 found =>
      simp [Reader.count, cells, Heap.set] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨rfl, by rw [overwrite, Nat.add_comm]; rfl, rfl⟩
  | holding =>
    cases step with
    | readNa2 found =>
      simp [Reader.count, Nat.add_comm 1, cells, Heap.set] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨rfl, by simpa [Reader.advance, Reader.count] using overwrite (1 + others) others, rfl⟩
  | done => cases step

private theorem pair_step {a b : Expr} {heap : Heap} {cfg : Config}
    (h : PoolStep ([a, b], heap) cfg) :
    (∃ e heap' children, HeadStep a heap e heap' children ∧ cfg = (e :: b :: children, heap')) ∨
    (∃ e heap' children, HeadStep b heap e heap' children ∧ cfg = (a :: e :: children, heap')) := by
  generalize eq : (([a, b], heap) : Config) = start at h
  cases h with
  | @schedule before after e e' _ heap' children step =>
    simp only [Prod.mk.injEq] at eq
    obtain ⟨threads, rfl⟩ := eq
    cases before with
    | nil =>
      simp at threads
      obtain ⟨rfl, rfl⟩ := threads
      exact .inl ⟨_, _, _, step, rfl⟩
    | cons first rest =>
      cases rest <;> simp at threads
      obtain ⟨rfl, rfl, rfl⟩ := threads
      exact .inr ⟨_, _, _, step, rfl⟩

private theorem reader_config_step {left right : Reader} {cfg : Config}
    (step : PoolStep (readerConfig left right) cfg) :
    ∃ left' right', cfg = readerConfig left' right' := by
  rcases pair_step step with ⟨_, _, _, h, rfl⟩ | ⟨e, heap, children, h, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := reader_step h
    exact ⟨left.advance, right, rfl⟩
  · have swapped : HeadStep right.expr (cells (right.count + left.count)) e heap children := by
      simpa [Nat.add_comm] using h
    obtain ⟨rfl, rfl, rfl⟩ := reader_step swapped
    exact ⟨left, right.advance, by simp [readerConfig, Nat.add_comm]⟩

private theorem readers_reach {start finish : Config} (path : Reaches start finish)
    (readers : ∃ left right, start = readerConfig left right) :
    ∃ left right, finish = readerConfig left right := by
  induction path with
  | refl => exact readers
  | step h _ ih =>
    obtain ⟨left, right, rfl⟩ := readers
    exact ih (reader_config_step h)

private theorem two_readers_safe : Safe (readerConfig .start .start) := by
  intro cfg path e mem
  obtain ⟨left, right, rfl⟩ := readers_reach path ⟨_, _, rfl⟩
  simp only [readerConfig, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact reader_not_stuck left right.count
  · simpa [readerConfig, Nat.add_comm] using reader_not_stuck right left.count

private theorem both_holding :
    Reaches (readerConfig .start .start) (readerConfig .holding .holding) := by
  have first : PoolStep (readerConfig .start .start) (readerConfig .holding .start) := by
    have h : HeadStep (.read .na1 base) (cells 0) (.read .na2 base) (cells 1) [] := by
      rw [← overwrite 0 1]
      exact .readNa1 (by simp [cells, Heap.set])
    exact .schedule (before := []) (after := [.read .na1 base]) h
  have second : PoolStep (readerConfig .holding .start) (readerConfig .holding .holding) := by
    have h : HeadStep (.read .na1 base) (cells 1) (.read .na2 base) (cells 2) [] := by
      rw [← overwrite 1 2]
      exact .readNa1 (by simp [cells, Heap.set])
    exact .schedule (before := [.read .na2 base]) (after := []) h
  exact .step first (.step second (.refl _))

-- The same-location readers are safe under every schedule and can overlap in phase 2.
example : NonracingThreadpool [.read .na2 base, .read .na2 base] (cells 2) :=
  safe_reachable_nonracing two_readers_safe both_holding

example : FromMathlib.Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
    (readerConfig .start .start) (readerConfig .holding .holding) :=
  iris_reaches_iff.mpr both_holding

example : NextAccesses [.read .na2 base, .read .na2 base] (cells 2) (.read, .na2) (.read, .na2) base :=
  ⟨[], _, [], _, [], rfl, .read, .read⟩

private def writer : Expr := .write .na1 base (.int 7)

-- Two identical expressions in different slots still race.
example : ¬ Safe ([writer, writer], cells 0) := by
  intro h
  have allowed := safe_nonracing h base (.write, .na1) (.write, .na1)
    ⟨[], _, [], _, [], rfl, .write, .write⟩
  cases allowed <;> rename_i h <;> cases h.1

example : PoolStep ([.fork writer, .value payload], cells 0)
    ([.value .poison, .value payload, writer], cells 0) :=
  .schedule (before := []) (after := [.value payload]) .fork

private def allocated : Heap := Heap.empty.initMem base 2

-- Freshness and freeing use the whole block, including negative base offsets.
example : HeadStep (.alloc 2) Heap.empty (.value (.loc base)) allocated [] :=
  .alloc (by decide) (fun _ => rfl)

example : HeadStep (.free 2 base) allocated (.value .poison) (allocated.freeMem base 2) [] := by
  refine .free (by decide) ?_
  intro i
  have h : base.offset + i - base.offset = i := by omega
  by_cases inRange : 0 ≤ i ∧ i < 2 <;>
    simp [allocated, Heap.initMem, Heap.empty, InRange, Location.shift, h, inRange]

private def dangling : Location := ⟨1, 0⟩
private def casHeap : Heap := Heap.empty.set base ⟨.rst 1, .loc base⟩
private def cas : Expr := .cas base (.loc dangling) (.int 7)

-- A dangling pointer comparison permits both a failing SC read and a racing SC write.
example : HeadStep cas casHeap (.value (.int 0)) casHeap [] :=
  .casFail (n := 1) (old := .loc base) (by simp [casHeap, Heap.set]) (.locNe (by decide))

private theorem cas_fault : HeadStep cas casHeap .stuck casHeap [] :=
  .casStuck (n := 1) (old := .loc base) (by simp [casHeap, Heap.set]) (by decide) (.locUnallocL (by decide))

example : ¬ Safe ([.read .na2 base, cas], casHeap) := by
  intro safe
  have scheduled := PoolStep.schedule (before := [.read .na2 base]) (after := []) cas_fault
  rcases safe _ (.step scheduled (.refl _)) .stuck (by simp) with h | ⟨_, _, _, h⟩ <;> cases h

end Silmaril.Semantics.Rust.RustBelt.Operational
