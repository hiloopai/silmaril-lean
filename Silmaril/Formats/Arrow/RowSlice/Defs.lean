module

public import Silmaril.Formats.Arrow.Events.Defs
public import Init.Data.List.Nat.TakeDrop

/-! Contiguous slices of ordered Arrow rows and already observed batch events. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.RowSlice

open Silmaril.Relational

/-- A zero-based row offset and a maximum result length. Natural subtraction
clips the window at EOF, including when the offset is past the final row. -/
structure Window where
  offset : Nat
  length : Nat

/-- The abstract table operation preserves relative order and duplicate rows. -/
def Window.select {α : Type*} (window : Window) (rows : List α) : List α :=
  (rows.drop window.offset).take window.length

def Window.keptCount (window : Window) (rowCount : Nat) : Nat :=
  min window.length (rowCount - window.offset)

/-- The part of the window still to apply after a batch of this size. -/
def Window.after (window : Window) (rowCount : Nat) : Window :=
  ⟨window.offset - rowCount, window.length - (rowCount - window.offset)⟩

/-- The local window at each original batch ordinal, in the same order. -/
def Window.batchWindows (window : Window) : List Nat → List Window
  | [] => []
  | count :: counts => window :: (window.after count).batchWindows counts

variable {Id Kind Error : Type*} {Value : Kind → Type*} {schema : Scan.Schema Id Kind}

/-- Slice every column by the same row positions. The explicit row count also
represents the slice at schema width zero. -/
def sliceBatch (window : Window) (batch : Events.Batch schema Value) : Events.Batch schema Value where
  rowCount := window.keptCount batch.rowCount
  values i := window.select (batch.values i)
  length_eq i := by simp [Window.select, Window.keptCount, batch.length_eq i]

/-- Keep one output batch at each original ordinal, even if the batch was
empty or the window selects none of its rows. Preserve the terminal outcome
of the observed trace, even when the requested window was already filled. -/
def sliceTrace (window : Window) (trace : Events.Trace schema Value Error) :
    Events.Trace schema Value Error :=
  ⟨List.zipWith sliceBatch (window.batchWindows (trace.batches.map (·.rowCount))) trace.batches,
    trace.termination⟩

/-- Preserve the exact opened schema and any open error. -/
def sliceEvents (window : Window) (stream : Events.EventStream Id Value Error) :
    Events.EventStream Id Value Error :=
  stream.map fun ⟨schema, trace⟩ => ⟨schema, sliceTrace window trace⟩

end Silmaril.Formats.Arrow.RowSlice
