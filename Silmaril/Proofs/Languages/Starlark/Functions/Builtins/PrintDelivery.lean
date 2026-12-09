module

public import Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Print.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.PrintDelivery

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Builtins.Print
open Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery

theorem delivers_iff (actual : Actual) (state : State) (out : Result) :
    Delivers actual state out ↔ deliver actual state = out := by
  constructor
  · intro ran
    cases ran with
    | preparation h => simp [deliver, (prepares_iff ..).mp h]
    | missing h off => simp [deliver, (prepares_iff ..).mp h, off]
    | full h on full => simp [deliver, (prepares_iff ..).mp h, on, Nat.not_lt.mpr full]
    | append h on fits => simp [deliver, (prepares_iff ..).mp h, on, fits]
  · intro eq
    subst out
    cases h : prepare state.heap actual with
    | error error => simpa [deliver, h] using Delivers.preparation ((prepares_iff ..).mpr h)
    | ok bytes =>
      have ready : Prepares state.heap actual (.ok bytes) := (prepares_iff ..).mpr h
      cases sink : state.printTrace with
      | none => simpa [deliver, h, sink] using Delivers.missing ready sink
      | some trace =>
        by_cases fits : trace.size < eventLimit
        · simpa [deliver, h, sink, fits] using Delivers.append ready sink fits
        · simpa [deliver, h, sink, fits] using Delivers.full ready sink (Nat.le_of_not_gt fits)

theorem deliver_staged (actual : Actual) {start : Nat} {source staged : State}
    (same : Lowering.StateMatch start source staged) :
    Related start (deliver actual source) (deliver actual staged) := by
  have prepareEq : prepare staged.heap actual = prepare source.heap actual := by rw [same.heap]
  simp only [deliver, prepareEq]
  cases prepare source.heap actual with
  | error error => exact .error same
  | ok bytes =>
    cases sink : source.printTrace with
    | none => simpa only [← same.printTrace, sink] using (Related.error (fault := .sinkMissing) same)
    | some trace =>
      have stagedSink : staged.printTrace = some trace := same.printTrace.symm.trans sink
      simp only [stagedSink]
      by_cases fits : trace.size < eventLimit
      · simp only [fits, ite_true]
        exact .ok ⟨same.heap, same.iterators, same.slots, same.reports, rfl, same.callableRender, same.frozenListIndexDiagnostic,
          same.recursiveCallDiagnostic, same.boundSearchIdentity, same.setCardinality, same.bindings⟩
      · simp only [fits, ite_false]
        exact .error same

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.PrintDelivery
