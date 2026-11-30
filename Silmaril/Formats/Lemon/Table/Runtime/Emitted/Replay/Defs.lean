module
public import Silmaril.Formats.Lemon.Table.Runtime.Emitted.Defs
public import Silmaril.Formats.Lemon.Semantics.Execution.Replay.Defs

namespace Silmaril.Formats.Lemon.Table.Runtime.Emitted

open Silmaril.Formats.Lemon.Semantics (knownInput)
open Silmaril.Formats.Lemon.Semantics.Replay (Input StateRow)

@[expose] public section

deriving instance DecidableEq for StateRow

/-- Name a sparse cell using the snapshot's own symbol numbering. -/
def Snapshot.namedCells (snapshot : Snapshot) (row : SparseRow) : List (Key × Decision) :=
  row.cells.filterMap fun (code, action) => snapshot.symbols[code]?.map (·, action)

def terminalName : Key → Option Lookahead
  | .terminal look => some look
  | .nonterminal _ => none

def nonterminalName : Key → Option String
  | .terminal _ => none
  | .nonterminal name => some name

def cellsBy {α : Type} (f : Key → Option α) (cells : List (Key × Decision)) : List (α × Decision) :=
  cells.filterMap fun (key, action) => (f key).map (·, action)

def Snapshot.namedRow (snapshot : Snapshot) (row : SparseRow) : StateRow :=
  let cells := snapshot.namedCells row
  ⟨cellsBy terminalName cells, row.default, cellsBy nonterminalName cells⟩

def Snapshot.sparseRows (snapshot : Snapshot) : List (Nat × SparseRow) :=
  snapshot.rows.flatten.map fun row => (row.state, row)

def Snapshot.rowAt (snapshot : Snapshot) (state : Nat) : Option SparseRow :=
  if state < snapshot.logicalStateCount then snapshot.sparseRows.lookup state else none

def Snapshot.rowView (snapshot : Snapshot) (state : Nat) : Option StateRow :=
  (snapshot.rowAt state).map snapshot.namedRow

/-- The terminal gates agree on both supports. The scope also compares the
metadata used after a direct miss and rules out state-table clipping. -/
def Snapshot.checkReplayMetadata (snapshot : Snapshot) (grammar : Grammar) (data : Input) : Bool :=
  decide (data.limit ≤ 2 * snapshot.logicalStateCount + 2) &&
    decide (snapshot.fallback = grammar.fallback ∧ snapshot.wildcard = grammar.wildcard) &&
    snapshot.symbols.toList.all (fun key => match key with
      | .terminal look => knownInput grammar look
      | .nonterminal _ => true) &&
    (.eof :: grammar.terminals.map Lookahead.token).all
      (fun look => snapshot.symbols.toList.contains (.terminal look))

/-- These finite keys are unique. Array and hash-map updates therefore give
the same hits as a sparse list lookup in the recorded order. -/
def Snapshot.checkReplayIndices (snapshot : Snapshot) (grammar : Grammar) : Bool :=
  decide (snapshot.symbols.toList.Nodup ∧ (snapshot.sparseRows.map Prod.fst).Nodup ∧
    (grammar.rules.toList.map Production.id).Nodup)

def Snapshot.checkReplayRow (snapshot : Snapshot) (data : Input) (state : Nat) : Bool :=
  decide (snapshot.rowView state = data.state state) &&
    ((snapshot.rowAt state).map fun row => decide ((row.cells.map Prod.fst).Nodup)).getD true

def Snapshot.checkReplayRange (snapshot : Snapshot) (data : Input) (start count : Nat) : Bool :=
  (List.range' start count).all (snapshot.checkReplayRow data)

def Snapshot.checkReplayBlocks (snapshot : Snapshot) (data : Input) : Nat → Bool
  | 0 => true
  | n + 1 => snapshot.checkReplayBlocks data n && snapshot.checkReplayRange data (64 * n) 64

end

end Silmaril.Formats.Lemon.Table.Runtime.Emitted
