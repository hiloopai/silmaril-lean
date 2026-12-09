module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBuilder
public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeRegions
public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBytes
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRCFG
import all Silmaril.Proofs.Machine.BNIL.VeIRSimulation

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- The fields inspected by `VeIR.constant`. Keeping them separate from
    the CFG avoids duplicating block prefixes during symbolic normalization. -/
structure RuntimeLiteralPool where
  nextName : Nat
  constants : Std.HashMap (Nat × UInt64) Ref
  decls : Array Instruction

def RuntimeLiteralPool.output (s : VeIR.Output) : RuntimeLiteralPool :=
  ⟨s.nextName, s.constants, s.constantDecls⟩

def RuntimeLiteralPool.allocate (s : RuntimeLiteralPool) (w : Width) (n : UInt64) : Ref × RuntimeLiteralPool :=
  match s.constants[(w.bits, n)]? with
  | some r => (r, s)
  | none =>
    let r := VeIR.intRef s!"%k{s.nextName}" w
    (r, ⟨s.nextName + 1, s.constants.insert (w.bits, n) r,
      s.decls.push (.bind r.name (.const w (mask w.bits n)))⟩)

theorem RuntimeLiteralPool.allocate_hit (s : RuntimeLiteralPool) (w : Width) (n : UInt64) (r : Ref)
    (cached : s.constants[(w.bits, n)]? = some r) : s.allocate w n = (r, s) := by
  simp [allocate, cached]

theorem RuntimeLiteralPool.allocate_known (s : RuntimeLiteralPool) (w : Width) (n : UInt64)
    (h : (s.constants[(w.bits, n)]?).isSome = true) :
    s.allocate w n = (s.constants[(w.bits, n)]?.getD default, s) := by
  cases eq : s.constants[(w.bits, n)]? <;> simp_all [allocate]

theorem RuntimeLiteralPool.allocate_cache (s : RuntimeLiteralPool) (w : Width) (n : UInt64)
    (key : Nat × UInt64) :
    (s.allocate w n).2.constants[key]? =
      if key = (w.bits, n) then some (s.allocate w n).1 else s.constants[key]? := by
  by_cases h : key = (w.bits, n)
  · subst key
    unfold allocate
    split <;> simp_all
  · unfold allocate
    split <;> simp [Std.HashMap.getElem?_insert, h, Ne.symm h]

private theorem RuntimeLiteralPool.allocated_here (s : RuntimeLiteralPool) (w : Width) (n : UInt64) :
    (s.allocate w n).2.constants[(w.bits, n)]? = some (s.allocate w n).1 := by
  simp [allocate_cache]

private theorem RuntimeLiteralPool.allocate_keeps (s : RuntimeLiteralPool) (w : Width) (n : UInt64)
    (key : Nat × UInt64) (ref : Ref) (h : s.constants[key]? = some ref) :
    (s.allocate w n).2.constants[key]? = some ref := by
  by_cases eq : key = (w.bits, n)
  · subst key
    simp [allocate_hit _ _ _ _ h, h]
  · simpa only [allocate_cache, eq, ite_false] using h

private theorem generated_value (name : Nat) : ∃ i : Nat, s!"%v{name}" = s!"%v{i}" := ⟨name, rfl⟩

local macro "locate_literal" : tactic => `(tactic|
  first
  | with_reducible apply RuntimeLiteralPool.allocated_here
  | apply RuntimeLiteralPool.allocated_here
  | with_reducible apply RuntimeLiteralPool.allocate_keeps
  | apply RuntimeLiteralPool.allocate_keeps)

def runtimeLiteral (s : VeIR.Output) (w : Width) (n : UInt64) : Ref × VeIR.Output :=
  let result := (RuntimeLiteralPool.output s).allocate w n
  (result.1, {s with nextName := result.2.nextName, constants := result.2.constants, constantDecls := result.2.decls})

theorem runtimeLiteral_run (s : VeIR.Output) (w : Width) (n : UInt64) :
    (VeIR.constant n w.bits).run s = .ok (runtimeLiteral s w n) := by
  have checked : Width.checked w.bits = .ok w := by
    cases w with
    | mk bits pos le => simp [Width.checked, pos, le]
  unfold VeIR.constant runtimeLiteral RuntimeLiteralPool.output RuntimeLiteralPool.allocate
  rw [StateT.run_bind, StateT.run_get]
  simp only [pure_bind]
  cases s.constants[(w.bits, n)]?
  · rw [checked]
    rfl
  · rfl

private theorem runtimeLiteral64_run (s : VeIR.Output) (n : UInt64) :
    (VeIR.constant n).run s = .ok (runtimeLiteral s w64 n) := runtimeLiteral_run s w64 n

private theorem runtimeLit_run (s : VeIR.Output) (n : Nat) :
    (VeIR.lit n).run s = .ok (runtimeLiteral s w64 n.toUInt64) := runtimeLiteral64_run s _

private theorem runtimeBin64_run (s : VeIR.Output) (op : BinOp) (a b : Ref) :
    (VeIR.bin op a b).run s = (VeIR.inst (.binop op w64 a b)).run s := rfl

private theorem runtimeBin1_run (s : VeIR.Output) (op : BinOp) (a b : Ref) :
    (VeIR.bin op a b 1).run s = (VeIR.inst (.binop op w1 a b)).run s := rfl

private theorem runtimeCmp64_run (s : VeIR.Output) (op : Pred) (a b : Ref) :
    (VeIR.cmp op a b).run s = (VeIR.inst (.icmp op w64 a b)).run s := rfl

private theorem runtimeBegin_run (s : VeIR.Output) (name : String) (args : List Ref) :
    (VeIR.begin name args).run s = .ok ((), {s with
      blocks := s.blocks.push ⟨name, args, #[], none⟩
      point := s.blocks.size
      localValues := {}}) := rfl

private theorem runtimeTerminate_run (s : VeIR.Output) (term : Terminator) :
    (VeIR.terminate term).run s = .ok ((), {s with blocks := s.blocks.modify s.point fun b => {b with term := some term}}) := rfl

private theorem runtimeModify_last {a : Array VeIR.DraftBlock} {x : VeIR.DraftBlock}
    {i : Nat} (h : i = a.size) (f : VeIR.DraftBlock → VeIR.DraftBlock) :
    (a.push x).modify i f = a.push (f x) := h ▸ modify_pushed a x f

private theorem runtime_except_pure {α : Type} (x : α) : (pure x : Except String α) = .ok x := rfl

/-- Normalize actual builder actions, retaining symbolic literal/cache state. -/
local macro "normalize_region_at" h:ident : tactic => `(tactic|
  simp only [StateT.run_bind, runtime_ok_bind, runtimeBegin_run, runtimeTerminate_run,
    runtimeLit_run, runtimeLiteral64_run,
    runtimeBin64_run, runtimeBin1_run, runtimeCmp64_run,
    veir_inst, VeIR.gepDyn, VeIR.branch, VeIR.condBranch, Op.resultType,
    runtimeLiteral, RuntimeLiteralPool.output, Array.size_push,
    Array.size_modify, runtimeModify_last, modify_pushed, StateT.run_pure, runtime_except_pure,
    RuntimeLiteralPool.allocate_known, RuntimeLiteralPool.allocate_cache, Option.isSome_some, Option.getD_some, show w64.bits = 64 by rfl,
    Prod.mk.injEq, reduceCtorEq, ite_true, ite_false, Nat.add_assoc] at $h:ident)

attribute [local irreducible] RuntimeLiteralPool.allocate

def runtimeDraft (b : VeIRCore.Block) : VeIR.DraftBlock := ⟨b.label, b.args, b.body, some b.term⟩

/-- The actual region builder emits the paired check and acceptance blocks,
    with the zero-offset specialization represented in the certificate. -/
theorem veir_regionDispatch_shape (r : MemRegion) (index offset : Nat) (fallback : String) (s t : VeIR.Output)
    (run : (VeIR.regionDispatch r index offset fallback).run s = .ok ((), t)) :
    ∃ guard : RegionGuardCode, ∃ accept : RegionAcceptCode,
      guard.index = index ∧ guard.fallback = fallback ∧
      t.blocks = (s.blocks.push (runtimeDraft guard.block)).push (runtimeDraft (accept.block guard)) ∧
      t.constants[(64, r.base)]? = some guard.base ∧ t.constants[(64, r.size.toUInt64)]? = some guard.size ∧
      (∀ j, ∃ n : Nat, guard.names j = s!"%v{n}") ∧
      (∃ n : Nat, accept.dataName = s!"%v{n}") ∧ (∃ n : Nat, accept.initName = s!"%v{n}") ∧
      match accept.prefixAdd with
      | none => offset = 0
      | some (name, ref) => (∃ n : Nat, name = s!"%v{n}") ∧ t.constants[(64, offset.toUInt64)]? = some ref := by
  unfold VeIR.regionDispatch at run
  split at run
  all_goals
    normalize_region_at run
    cases Except.ok.inj run
  · rename_i zero
    refine ⟨⟨fun j => (#[_, _, _, _, _, _, _] : Array String)[j.val], _, _, index, fallback⟩,
      ⟨_, _, none⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, beq_iff_eq.mp zero⟩
    · repeat' locate_literal
    · repeat' locate_literal
    · intro j
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => exact generated_value _
    · exact generated_value _
    · exact generated_value _
  · refine ⟨⟨fun j => (#[_, _, _, _, _, _, _] : Array String)[j.val], _, _, index, fallback⟩,
      ⟨_, _, some (_, _)⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · repeat' locate_literal
    · repeat' locate_literal
    · intro j
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => exact generated_value _
    · exact generated_value _
    · exact generated_value _
    · refine ⟨generated_value _, ?_⟩
      repeat' locate_literal

/-- A region pair located in the complete output of the region loop. -/
structure RegionDraftAt (layout : MemoryLayout) (r : MemRegion) (index offset : Nat) (out : VeIR.Output) where
  guard : RegionGuardCode
  accept : RegionAcceptCode
  indexEq : guard.index = index
  fallback : guard.fallback = if index + 1 < layout.regions.length then s!"region{index + 1}" else "trap"
  guardAt : runtimeDraft guard.block ∈ out.blocks
  acceptAt : runtimeDraft (accept.block guard) ∈ out.blocks
  base : out.constants[(64, r.base)]? = some guard.base
  size : out.constants[(64, r.size.toUInt64)]? = some guard.size
  temp : ∀ j, ∃ n : Nat, guard.names j = s!"%v{n}"
  dataTemp : ∃ n : Nat, accept.dataName = s!"%v{n}"
  initTemp : ∃ n : Nat, accept.initName = s!"%v{n}"
  add : match accept.prefixAdd with
    | none => offset = 0
    | some (name, ref) => (∃ n : Nat, name = s!"%v{n}") ∧ out.constants[(64, offset.toUInt64)]? = some ref

private theorem keepsClosed_mem {s t : VeIR.Output} (ext : OutputExtends s t)
    (b : VeIRCore.Block) (h : runtimeDraft b ∈ s.blocks) : runtimeDraft b ∈ t.blocks := by
  obtain ⟨i, hi, atIndex⟩ := Array.mem_iff_getElem.mp h
  exact Array.mem_of_getElem? (ext.keepsClosed i _ ((Array.getElem?_eq_getElem hi).trans (congrArg some atIndex)) rfl)

private theorem effectEmitRegion (layout : MemoryLayout) (item : MemRegion × Nat) (offset : Nat) :
    BuilderEffect (emitRegion layout item offset) := by
  rcases item with ⟨r, i⟩
  exact effectBind (effectRegion _ _ _ _) fun _ => effectPure _

private theorem monoEmitRegion (layout : MemoryLayout) (item : MemRegion × Nat) (offset : Nat) :
    EmitMono (fun _ => True) (emitRegion layout item offset) (fun _ _ => True) := by
  rcases item with ⟨r, i⟩
  exact EmitMono.bind (veir_regionDispatch_mono _ _ _ _) fun _ => pureMono _ _

private theorem region_drafts_forIn (layout : MemoryLayout) (items : List (MemRegion × Nat))
    (s t : VeIR.Output) (offset total : Nat) (run : (forIn items offset (emitRegion layout)).run s = .ok (total, t)) :
    ∀ j r i, items[j]? = some (r, i) →
      Nonempty (RegionDraftAt layout r i ((items.take j).foldl (fun n item => n + item.1.size) offset) t) := by
  induction items generalizing s offset with
  | nil => simp
  | cons item remaining ih =>
    rcases item with ⟨region, index⟩
    rw [List.forIn_cons, StateT.run_bind] at run
    obtain ⟨⟨status, mid⟩, one, rest⟩ := veir_except_bind_ok run
    change ((VeIR.regionDispatch region index offset
      (if index + 1 < layout.regions.length then s!"region{index + 1}" else "trap") >>= fun _ =>
      pure (.yield (offset + region.size) : ForInStep Nat)).run s = .ok (status, mid)) at one
    rw [StateT.run_bind] at one
    obtain ⟨⟨_, emitted⟩, dispatch, yielded⟩ := veir_except_bind_ok one
    cases Except.ok.inj yielded
    change (forIn remaining (offset + region.size) (emitRegion layout)).run emitted = .ok (total, t) at rest
    intro j r i found
    cases j with
    | zero =>
      have eq : (region, index) = (r, i) := Option.some.inj found
      cases Prod.mk.inj eq |>.1
      cases Prod.mk.inj eq |>.2
      obtain ⟨guard, accept, guardIndex, fallback, code, base, size, temp, dataTemp, initTemp, add⟩ :=
        veir_regionDispatch_shape region index offset _ s emitted dispatch
      have preserved := (EmitMono.forIn remaining (offset + region.size) (fun _ _ => True) (emitRegion layout)
        (fun a _ n => (monoEmitRegion layout a n).weaken (fun _ h => h) (fun status _ _ => by cases status <;> trivial)))
        _ _ _ trivial rest |>.1
      have ext := effectApplied rest (effectForIn _ _ _ (fun a _ n => effectEmitRegion layout a n))
      refine ⟨⟨guard, accept, guardIndex, fallback, ?_, ?_, ext.cache _ _ base, ext.cache _ _ size, temp, dataTemp, initTemp, ?_⟩⟩
      · exact keepsClosed_mem preserved _ (by rw [code]; exact Array.mem_push.mpr (.inl Array.mem_push_self))
      · exact keepsClosed_mem preserved _ (by rw [code]; exact Array.mem_push_self)
      · cases v : accept.prefixAdd with
        | none => simpa only [v, List.take_zero, List.foldl_nil] using add
        | some pair =>
          obtain ⟨name, ref⟩ := pair
          rw [v] at add
          exact ⟨add.1, ext.cache _ _ add.2⟩
    | succ j =>
      exact ih emitted (offset + region.size) rest j r i found

private theorem foldl_zip_size (rows : List MemRegion) (count index : Nat) :
    (rows.zipIdx index).foldl (fun n item => n + item.1.size) count = rows.foldl (fun n r => n + r.size) count := by
  induction rows generalizing count index with
  | nil => rfl
  | cons r tail ih => simp [ih]

private theorem take_zip_regions (rows : List MemRegion) (n index : Nat) :
    (rows.zipIdx index).take n = (rows.take n).zipIdx index := by
  induction rows generalizing n index with
  | nil => simp
  | cons r tail ih => cases n <;> simp [ih]

/-- The actual region loop supplies a paired draft for each entry in layout
    order. Its flat offset is the cumulative size of the preceding regions. -/
theorem veir_regionLoop_shape (layout : MemoryLayout) (s t : VeIR.Output) (total : Nat)
    (run : (forIn layout.regions.zipIdx 0 (emitRegion layout)).run s = .ok (total, t)) :
    ∀ i r, layout.regions[i]? = some r → Nonempty (RegionDraftAt layout r i (regionInitOffset layout i) t) := by
  intro i r h
  have located : layout.regions.zipIdx[i]? = some (r, i) := by
    simp [List.getElem?_zipIdx, h]
  simpa only [take_zip_regions, foldl_zip_size, regionInitOffset] using
    region_drafts_forIn layout layout.regions.zipIdx s t 0 total run i r i located

/-- The first block of the byte loop takes the two pointers produced by
    region resolution and transfers zero to both loop arguments. -/
theorem veir_memoryLoop_start_emitted (s t : VeIR.Output) (run : VeIR.memoryLoop.run s = .ok ((), t)) :
    ∃ zero : Ref, runtimeDraft ⟨"accessStart", [VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"],
      #[], .br ⟨"byteLoop", [zero, zero]⟩⟩ ∈ t.blocks ∧ t.constants[(64, (0 : UInt64))]? = some zero := by
  unfold VeIR.memoryLoop at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨_, openStart⟩, opening, rest⟩ := veir_except_bind_ok run
  rw [StateT.run_bind] at rest
  obtain ⟨⟨zero, withZero⟩, literal, rest⟩ := veir_except_bind_ok rest
  rw [StateT.run_bind] at rest
  obtain ⟨⟨_, closed⟩, branched, rest⟩ := veir_except_bind_ok rest
  have closedAt : closed.blocks[s.blocks.size]? = some (runtimeDraft ⟨"accessStart",
      [VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"], #[], .br ⟨"byteLoop", [zero, zero]⟩⟩) := by
    have ⟨sameBlocks, samePoint⟩ := veir_constant_blocks _ _ _ _ _ literal
    rw [VeIR.branch, runtimeTerminate_run] at branched
    cases Except.ok.inj branched
    cases Except.ok.inj opening
    simp [runtimeDraft, sameBlocks, samePoint, modify_pushed]
  have preserved : OutputExtends closed t := by
    refine (show EmitMono (fun _ => True) _ (fun _ _ => True) from ?_) _ _ _ trivial rest |>.1
    refine EmitMono.bind (veir_begin_mono _ _) fun _ =>
      EmitMono.bind (openCmp _ _ _ _) fun _ => EmitMono.bind (sealCond _ _ _) fun _ =>
      EmitMono.bind (veir_begin_mono _ _) fun _ => ?_
    refine EmitMono.bind (veir_constant_mono _ _) fun _ => EmitMono.bind (openBin _ _ _ _) fun _ =>
      EmitMono.bind (openBin _ _ _ _) fun _ => EmitMono.bind (openIsNonzero _) fun _ =>
      EmitMono.bind (openSelect _ _ _ _) fun _ => EmitMono.bind (veir_constant_mono _ _) fun _ =>
      EmitMono.bind (openBin _ _ _ _) fun _ => EmitMono.bind (openGepDyn _ _ _) fun _ =>
      EmitMono.bind (openGepDyn _ _ _) fun _ => EmitMono.bind (openBin _ _ _ _) fun _ =>
      EmitMono.bind (openIsNonzero _) fun _ => EmitMono.bind (sealCond _ _ _) fun _ => ?_
    refine EmitMono.bind (veir_begin_mono _ _) fun _ => EmitMono.bind (openBin _ _ _ _) fun _ =>
      EmitMono.bind (openConvert _ _ _ _) fun _ => EmitMono.bind (openStore _ _ _) fun _ =>
      EmitMono.bind (veir_constant_mono _ _) fun _ => EmitMono.bind (openStore _ _ _) fun _ =>
      EmitMono.bind (sealBranch _ _) fun _ => EmitMono.bind (veir_begin_mono _ _) fun _ =>
      EmitMono.bind (openInitialized _) fun _ => EmitMono.bind (openLoad _ _) fun _ =>
      EmitMono.bind (openConvert _ _ _ _) fun _ => EmitMono.bind (openBin _ _ _ _) fun _ =>
      EmitMono.bind (openBin _ _ _ _) fun _ => sealBranch _ _
  have tailEffect : RuntimeBuilderExtends closed t := by
    refine effectApplied rest ?_
    repeat' first
      | with_reducible
        first
        | apply effectBegin
        | apply effectCmp
        | apply effectCond
        | apply effectBin
        | apply effectSelect
        | apply effectLit
        | apply effectConstant
        | apply effectGepDyn
        | apply effectLoad
        | apply effectConvert
        | apply effectStoreWord
        | apply effectBranch
        | apply effectInitialized
        | apply effectBind
        | intro _
      | unfold VeIR.isNonzero
  have countAt := constant_cached_of_run _ withZero w64 0 zero literal
  have afterClose := (effectApplied branched (effectBranch _ _)).cache _ _ countAt
  exact ⟨zero, Array.mem_of_getElem? (preserved.keepsClosed _ _ closedAt rfl), tailEffect.cache _ _ afterClose⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
