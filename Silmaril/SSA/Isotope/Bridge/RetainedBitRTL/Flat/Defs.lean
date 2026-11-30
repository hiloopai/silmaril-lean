module

public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.Reverse.Defs

/-! # The one-register fragment in scoped flat LambdaSSA

The mutable endpoint already uses the named flat `LambdaRTL.CFG` block list
with full-table cyclic lookup. Its forward interpreter searches only a
suffix after each hit, so it cannot implement this fragment's feedback.
The other endpoint is the scoped positional `LambdaSSA.FiniteCFG`. It keeps
one captured Bit at entry, a Bit argument at each block, and the same
ordered Bit exits as the direct retained-Bit spelling.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL.Flat

open LambdaSSA (FiniteCFG)
open LetCase.LocallyNameless (Tm)
open Silmaril.Elgot.ITree (Tree HasTrace)
open Silmaril.Logic.ITree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseBind.BitQuery (Op)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit (Instr)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles (Table)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check (Witness)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll (Result)

abbrev Code (K m : Nat) := FiniteCFG Instr (K + 1) m 1

variable {K L m n : Nat}

local instance : DecidableEq Instr :=
  show DecidableEq Op from fun
    | .ask x, .ask y => decidable_of_iff (x = y) (by simp)

def index (j : Label K m) : Fin (K + 1 + m) := finSumFinEquiv j

def bitTerm (b : Bool) : Tm Empty Instr n :=
  if b then .inr .unit else .inl .unit

def send (j : Label K m) (slot : Fin n) : LambdaSSA.Flat Instr (K + 1 + m) n :=
  .case (.bv slot) (.br (index j) (bitTerm false)) (.br (index j) (bitTerm true))

/-- Reproduce the literal retained-Bit row, including its tests of the
incoming Bit and its re-encoding of the newest payload. -/
def row : Row K m → LambdaSSA.Flat Instr (K + 1 + m) 2
  | .jump j => send j 0
  | .ask op l r => .case (.op (.ask op) (.case (.bv 0) (bitTerm false) (bitTerm true)))
      (.case (.bv 1) (send l 1) (send l 1))
      (.case (.bv 1) (send r 1) (send r 1))

def encode (t : TableRTL K m) : Code K m :=
  ⟨.br (index (.inl t.start)) (.bv 0), fun i => row (t.row i)⟩

/-- Check the named graph with the original fragment validator. -/
def ofNamed? (g : Graph K m) : Option (Code K m) :=
  (RetainedBitRTL.admit? g).map encode

/-- Check a source table with the original newest-Bit reverse. -/
def ofSource? (t : Table K m) : Option (Code K m) :=
  (raise? t).map encode

/-- Read a candidate target from the false side of a sent Bit. -/
def readSend? : LambdaSSA.Flat Instr (K + 1 + m) n → Option (Label K m)
  | .case _ (.br j _) _ => some (finSumFinEquiv.symm j)
  | _ => none

def readRow? (code : LambdaSSA.Flat Instr (K + 1 + m) 2) : Option (Row K m) :=
  match code with
  | .case (.op (.ask op) _) (.case _ l _) (.case _ r _) => do
      let left ← readSend? l
      let right ← readSend? r
      pure (.ask op left right)
  | other => (readSend? other).map .jump

def candidate? (g : Code K m) : Option (TableRTL K m) := do
  let .br j _ := g.entry | none
  let .inl start := finSumFinEquiv.symm j | none
  let rows ← NamedFlat.tabulate (K + 1) fun i => readRow? (g.block i)
  pure ⟨start, rows⟩

/-- A candidate is accepted only if the entry and every finite row of its
re-encoding equal the actual flat syntax. This checks both copies of each
arm, all variable slots, and the exact Bit operands. -/
def admit? (g : Code K m) : Option (TableRTL K m) :=
  match candidate? g with
  | none => none
  | some t =>
    if (encode t).entry = g.entry ∧ ∀ i, (encode t).block i = g.block i then some t else none

/-- Run the original flat graph through the native positional interpreter. -/
noncomputable def run (g : Code K m) (b : Bool) : Tree Events Result :=
  runLiteral g.erase b

def compare? (g : Code K m) (h : Code L m) : Option Bool := do
  let t ← admit? g
  let u ← admit? h
  pure (t.check u)

def counterexample? (g : Code K m) (h : Code L m) : Option (Witness m) := do
  let t ← admit? g
  let u ← admit? h
  t.counterexample u

noncomputable def translate (g : Code K m) (h : Code L m) (b : Bool) :
    TraceInstitution.Sentence.{0,0} Source.Handled.signature :=
  ⟨Result, run g b, HasTrace (run h b)⟩

end Silmaril.Isotope.Bridge.RetainedBitRTL.Flat
