module

public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Institution.Defs
import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Flat.InstructionMap.Thms

public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL.Flat.Proofs

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA (FiniteCFG)
open Silmaril.Logic.ITree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles (Table)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution
  renaming opcodeMap → opcode, mapTable → mapRetainedTable, mapProgram → mapRetainedProgram,
    Sentence.map → mapRetainedSentence

universe w
variable {K m : Nat}

theorem encode_map (f : Bool → Bool) (t : TableRTL K m) :
    encode (t.mapOpcode f) = (encode t).mapInstr (opcode f) := by
  have block (r : Row K m) : row (r.mapOpcode f) = (row r).mapInstr (opcode f) := by
    cases r <;> rfl
  simp only [encode, TableRTL.mapOpcode, FiniteCFG.mapInstr, block]
  rfl

theorem written_map (f : Bool → Bool) (t : TableRTL K m) :
    (t.mapOpcode f).written = t.written.mapOp f := by
  have body (r : Row K m) : (r.mapOpcode f).body = r.body.mapOp f := by cases r <;> rfl
  simp only [TableRTL.written, TableRTL.mapOpcode, CFG.mapOp, CFG.Block.mapOp, List.map_map,
    Function.comp_def, body]
  rfl

theorem direct_map (f : Bool → Bool) (t : TableRTL K m) :
    (t.mapOpcode f).direct = mapRetainedTable f t.direct := by
  have program (r : Row K m) :
      (r.mapOpcode f).program forward = mapRetainedProgram f (r.program forward) := by
    cases r <;> rfl
  simp only [TableRTL.direct, TableRTL.mapOpcode, mapRetainedTable, program]

theorem admit_map (f : Bool → Bool) {g : Code K m} {t : TableRTL K m}
    (h : admit? g = some t) :
    admit? (g.mapInstr (opcode f)) = some (t.mapOpcode f) :=
  admit_iff.mpr (encode_map f t |>.trans
    (congrArg (FiniteCFG.mapInstr (opcode f)) (admit_iff.mp h)))

theorem ofNamed_map (f : Bool → Bool) {g : Graph K m} {t : TableRTL K m}
    (h : RetainedBitRTL.admit? g = some t) :
    ofNamed? (g.mapOp f) = (ofNamed? g).map (FiniteCFG.mapInstr (opcode f)) := by
  have mapped : RetainedBitRTL.admit? (g.mapOp f) = some (t.mapOpcode f) := by
    rw [← RetainedBitRTL.admit_sound h, ← written_map]
    exact RetainedBitRTL.admit_written _
  simp [ofNamed?, h, mapped, encode_map]

theorem ofSource_map (f : Bool → Bool) {g : Table K m} {t : TableRTL K m}
    (h : raise? g = some t) :
    ofSource? (mapRetainedTable f g) =
      (ofSource? g).map (FiniteCFG.mapInstr (opcode f)) := by
  have mapped : raise? (mapRetainedTable f g) = some (t.mapOpcode f) :=
    raise_iff.mpr (direct_map f t |>.trans (congrArg (mapRetainedTable f) (raise_iff.mp h)))
  simp [ofSource?, h, mapped, encode_map]

theorem read_eq (g : Code K m) (h : (admit? g).isSome) : admit? g = some (read g h) :=
  (Option.some_get h).symm

private theorem read_map (f : Bool → Bool) (g : Code K m) (h : (admit? g).isSome)
    (h' : (admit? (g.mapInstr (opcode f))).isSome) :
    read (g.mapInstr (opcode f)) h' = (read g h).mapOpcode f :=
  Option.get_of_eq_some h' (admit_map f (read_eq g h))

theorem admitted_map (f : Bool → Bool) {s : Sentence} (h : s.Admitted) : (s.map f).Admitted := by
  constructor
  · change (admit? (s.left.mapInstr (opcode f))).isSome
    simp only [admit_map f (read_eq _ h.1), Option.isSome_some]
  · change (admit? (s.right.mapInstr (opcode f))).isSome
    simp only [admit_map f (read_eq _ h.2), Option.isSome_some]

theorem toNamed_map (f : Bool → Bool) (s : Sentence) (h : s.Admitted) (h' : (s.map f).Admitted) :
    (s.map f).toNamed h' = ((s.toNamed h).1.mapOp f, (s.toNamed h).2.mapOp f) := by
  simp only [Sentence.toNamed, Sentence.map, read_map f s.left h.1, read_map f s.right h.2, written_map]

theorem toSource_map (f : Bool → Bool) (s : Sentence) (h : s.Admitted) (h' : (s.map f).Admitted) :
    (s.map f).toSource h' = (s.toSource h).map f := by
  simp only [Sentence.toSource, Sentence.map, read_map f s.left h.1, read_map f s.right h.2,
    direct_map, mapRetainedSentence]

theorem map_id (s : Sentence) : s.map id = s := by
  have op : opcode id = id := by
    funext o
    cases o
    rfl
  cases s
  simp only [Sentence.map, op, FiniteCFG.mapInstr_id]

theorem map_comp (f g : Bool → Bool) (s : Sentence) : s.map (g ∘ f) = (s.map f).map g := by
  have op : opcode (g ∘ f) = opcode g ∘ opcode f := by
    funext o
    cases o
    rfl
  simp only [Sentence.map, FiniteCFG.mapInstr_comp, op]

theorem trace_eq_named (s : Sentence) (h : s.Admitted) (b : Bool) :
    s.trace b = RetainedBitRTL.translate (s.toNamed h).1 (s.toNamed h).2 b := by
  simp only [Sentence.trace, Sentence.toNamed, translate, RetainedBitRTL.translate,
    run_eq_named (read_eq _ h.1), run_eq_named (read_eq _ h.2)]

private theorem run_read (g : Code K m) (h : (admit? g).isSome) (b : Bool) :
    run g b = Source.runAt (read g h).direct (read g h).direct.start b :=
  run_eq_source (read_eq g h) (raise_iff.mpr rfl) b

theorem trace_eq_source (s : Sentence) (h : s.Admitted) (b : Bool) :
    s.trace b = Source.Handled.translate (s.toSource h) b := by
  simp only [Sentence.trace, translate, Sentence.toSource, Source.Handled.translate, run_read _ h.1,
    run_read _ h.2]

theorem satisfies_source (s : Sentence) (h : s.Admitted) (M : Model.{0,w} Source.Handled.signature.toSignature) :
    s.Satisfies M ↔ Source.Handled.Satisfies M (s.toSource h) := by
  simp only [Sentence.Satisfies, Source.Handled.Satisfies, Sentence.toSource, run_read _ h.1, run_read _ h.2]

theorem trace_map (f : Equiv.Perm Bool) (s : Sentence) (h : s.Admitted) (b : Bool) :
    (s.map f).trace b = (s.trace b).translate (Source.Handled.opcodeMap f) := by
  rw [trace_eq_source (s.map f) (admitted_map f h), trace_eq_source s h,
    toSource_map f s h (admitted_map f h), Source.Handled.translate_map]

theorem trace_range_map (f : Equiv.Perm Bool) (s : Sentence) (h : s.Admitted) :
    Set.range (s.map f).trace =
      (fun p => p.translate (Source.Handled.opcodeMap f)) '' Set.range s.trace := by
  rw [← Set.range_comp']
  exact congrArg Set.range (funext (trace_map f s h))

end Silmaril.Isotope.Bridge.RetainedBitRTL.Flat.Proofs
