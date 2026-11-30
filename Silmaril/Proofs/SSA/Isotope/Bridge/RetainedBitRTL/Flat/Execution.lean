module

public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Defs
import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Thms

public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL.Flat.Proofs

open LambdaSSA (FiniteCFG)
open Silmaril.Elgot.ITree (HasTrace)
open Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits (Bits Leaf)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit
  (Instr payloadCase queryTerm at_header)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees
  (Program Transfer push emptyHistory)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles (Table)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check (Witness)

variable {K L m n : Nat}

private theorem index_val (j : Label K m) (b : Bool) :
    (index j).val = (forward j b).action.1.index := by
  cases j <;> rfl

private theorem send_erase (j : Label K m) (slot : Fin n) :
    (send j slot).erase = payloadCase slot.val (fun b => (forward j b).action) := by
  cases j <;> rfl

private theorem rename_send (j : Label K m) :
    (payloadCase 0 (fun b => (forward j b).action)).renameVars Nat.succ =
      payloadCase 1 (fun b => (forward j b).action) := by
  cases j <;> rfl

private theorem row_erase (r : Row K m) :
    (row r).erase = (r.program forward).written emptyHistory := by
  cases r with
  | jump j =>
    simpa only [row, Row.program, Program.written, push, Fin.cases_zero, Fin.val_zero] using
      send_erase j (0 : Fin 2)
  | ask op l r =>
    simp only [row, Row.program, Program.written, push, Fin.cases_zero,
      LambdaSSA.Flat.erase, Morphism.CaseSSA.erase, queryTerm, send_erase, rename_send]
    rfl

theorem encode_erase (t : TableRTL K m) : (encode t).erase = t.direct.source := by
  simp only [encode, FiniteCFG.erase, LambdaSSA.Flat.erase, Morphism.CaseSSA.erase,
    index_val (.inl t.start) false, forward, Transfer.action, Leaf.index,
    TableRTL.direct, Table.source, Table.enter, row_erase]
  rfl

theorem encode_typed (t : TableRTL K m) :
    (encode t).HasType (.snoc .nil Bit) (fun _ => Bit) (fun _ => Bit) := by
  constructor
  · apply LambdaSSA.Flat.hasType_of_erase
    simpa [encode, LambdaSSA.Flat.erase, Morphism.CaseSSA.erase, index_val (.inl t.start) false,
      forward, Transfer.action, Leaf.index, Bits, BoundCtx.toList] using
      (LambdaSSA.Region.ValueBranches.br (at_header t.start)
        (LambdaSSA.Tm.BranchValue.var (i := 0) (Γ := [Bit]) rfl) :
        LambdaSSA.Region.ValueBranches [Bit] (.br t.start.val (.var 0) : LambdaSSA.Region Instr)
          (Bits (K+1) ++ Bits m)).hasType
  · intro i
    apply LambdaSSA.Flat.hasType_of_erase
    simpa [encode, row_erase, Bits, BoundCtx.toList] using
      ((t.row i).program forward).written_typed (Γ := [Bit]) emptyHistory |>.hasType

theorem admit_sound {g : Code K m} {t : TableRTL K m} (h : admit? g = some t) :
    encode t = g := by
  unfold admit? at h
  split at h
  · contradiction
  · split at h
    · cases Option.some.inj h
      obtain ⟨entry, rows⟩ := ‹_ ∧ _›
      cases g
      exact congrArg₂ FiniteCFG.mk entry (funext rows)
    · contradiction

private theorem tabulate_some {A : Type} {count : Nat} (f : Fin count → A) :
    NamedFlat.tabulate count (fun i => some (f i)) = some f := by
  induction count with
  | zero =>
    change some (Fin.elim0 : Fin 0 → A) = some f
    exact congrArg some (funext fun i => Fin.elim0 i)
  | succ count ih =>
    simp only [NamedFlat.tabulate, Option.bind_some, ih, Option.map_some]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem read_row (r : Row K m) : readRow? (row r) = some r := by
  cases r <;> simp [row, readRow?, send, readSend?, index]

theorem admit_encode (t : TableRTL K m) : admit? (encode t) = some t := by
  have candidate : candidate? (encode t) = some t := by
    simp [candidate?, encode, index, read_row, tabulate_some]
  simp [admit?, candidate]

theorem run_eq_named {g : Code K m} {t : TableRTL K m}
    (h : admit? g = some t) (b : Bool) :
    run g b = RetainedBitRTL.run t.written b := by
  have reverse : raise? t.direct = some t := raise_iff.mpr rfl
  rw [← admit_sound h, run, encode_erase]
  exact (run_eq_raised reverse b).symm

theorem counterexample_trace {g : Code K m} {h : Code L m} {w : Witness m}
    (found : counterexample? g h = some w) :
    HasTrace (run g w.input) (trace w.word w.observation.outcome) ∧
      ¬ HasTrace (run h w.input) (trace w.word w.observation.outcome) := by
  cases left : admit? g <;> cases right : admit? h <;>
    simp [counterexample?, left, right] at found
  rename_i t u
  rw [run_eq_named left, run_eq_named right]
  exact RetainedBitRTL.counterexample_trace (admit_written t) (admit_written u) found

end Silmaril.Isotope.Bridge.RetainedBitRTL.Flat.Proofs
