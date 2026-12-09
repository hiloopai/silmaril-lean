module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeAccess
public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeEntry
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeEntry
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBase
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeHeader
import all Silmaril.Proofs.Machine.BNIL.VeIRMemory
import all Silmaril.Proofs.Machine.BNIL.VeIRSimulation

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- The seven SSA results and two hoisted operands of the region guard. -/
structure RegionGuardCode where
  names : Fin 7 → String
  base : Ref
  size : Ref
  index : Nat
  fallback : String

def RegionGuardCode.checkLabel (c : RegionGuardCode) : String := s!"region{c.index}"
def RegionGuardCode.acceptLabel (c : RegionGuardCode) : String := s!"region{c.index}ok"

abbrev addrRef : Ref := VeIR.intRef "%address"
abbrev widthRef : Ref := VeIR.intRef "%width"

def RegionGuardCode.block (c : RegionGuardCode) : VeIRCore.Block :=
  let n := c.names
  ⟨c.checkLabel, [],
    #[.bind (n 0) (.binop .sub w64 addrRef c.base),
      .bind (n 1) (.icmp .uge w64 addrRef c.base),
      .bind (n 2) (.icmp .ule w64 widthRef c.size),
      .bind (n 3) (.binop .sub w64 c.size widthRef),
      .bind (n 4) (.icmp .ule w64 (VeIR.intRef (n 0)) (VeIR.intRef (n 3))),
      .bind (n 5) (.binop .and w1 (VeIR.intRef (n 2) w1) (VeIR.intRef (n 4) w1)),
      .bind (n 6) (.binop .and w1 (VeIR.intRef (n 1) w1) (VeIR.intRef (n 5) w1))],
    .condBr (VeIR.intRef (n 6) w1) ⟨c.acceptLabel, []⟩ ⟨c.fallback, []⟩⟩

private abbrev writeInt (s : VeIRCore.State) (name : String) (w : Width) (v : UInt64) : VeIRCore.State :=
  {s with values := s.values.insert name (.int w v)}

private theorem execBin64 {s : VeIRCore.State} {name : String} {l r : Ref} {x y : UInt64}
    (left : s.integer w64 l = .ok x) (right : s.integer w64 r = .ok y) :
    execInstruction s (.bind name (.binop .sub w64 l r)) = .ok (writeInt s name w64 (x - y)) := by
  simp [execInstruction, evalOp, left, right, evalBin, BinOp.isShift,
    show w64.bits = 64 by rfl, runtime_mask64, bind, Except.bind, pure, Except.pure]

private theorem execCmp64 {s : VeIRCore.State} {name : String} {l r : Ref} {x y : UInt64}
    (op : Pred) (left : s.integer w64 l = .ok x) (right : s.integer w64 r = .ok y) :
    execInstruction s (.bind name (.icmp op w64 l r)) = .ok (writeInt s name w1 (truth (evalPred op w64 x y))) := by
  simp [execInstruction, evalOp, left, right, bind, Except.bind, pure, Except.pure]

private theorem execAnd1 {s : VeIRCore.State} {name : String} {l r : Ref} {x y : Bool}
    (left : s.integer w1 l = .ok (truth x)) (right : s.integer w1 r = .ok (truth y)) :
    execInstruction s (.bind name (.binop .and w1 l r)) = .ok (writeInt s name w1 (truth (x && y))) := by
  cases x <;> cases y <;> simp [execInstruction, evalOp, left, right, evalBin, BinOp.isShift, truth,
    bind, Except.bind, pure, Except.pure]

/-- The exact seven arithmetic and comparison instructions in `regionN`
    take the in-bounds edge iff the source region contains the whole access.
    Unrelated SSA references and all allocations are preserved. -/
theorem veir_region_guard_steps (blocks : Blocks) (arity : Nat) (c : RegionGuardCode)
    (st : VeIRCore.State) (r : MemRegion) (addr : UInt64) (width : Nat) (dest : VeIRCore.Block)
    (sizeBound : r.size < 2^64) (widthBound : width < 2^64)
    (distinct : ∀ i j, c.names i = c.names j → i = j)
    (separate : ∀ i, c.names i ∉ [addrRef.name, widthRef.name, c.base.name, c.size.name])
    (address : st.integer w64 addrRef = .ok addr) (span : st.integer w64 widthRef = .ok width.toUInt64)
    (base : st.integer w64 c.base = .ok r.base) (size : st.integer w64 c.size = .ok r.size.toUInt64)
    (found : blocks[if r.contains addr width then c.acceptLabel else c.fallback]? = some dest)
    (args : dest.args = []) :
    ∃ next, Steps blocks arity ⟨c.block, 0, st⟩ 8 ⟨dest, 0, next⟩ ∧
      next.integer w64 (VeIR.intRef (c.names 0)) = .ok (addr - r.base) ∧ next.memory = st.memory ∧
      ∀ name, (∀ i, c.names i ≠ name) → next.values[name]? = st.values[name]? := by
  let n := c.names
  let off := addr - r.base
  let present := evalPred .uge w64 addr r.base
  let widthFits := evalPred .ule w64 width.toUInt64 r.size.toUInt64
  let limit := r.size.toUInt64 - width.toUInt64
  let offsetFits := evalPred .ule w64 off limit
  let inner := widthFits && offsetFits
  let accepted := present && inner
  let s₁ := writeInt st (n 0) w64 off
  let s₂ := writeInt s₁ (n 1) w1 (truth present)
  let s₃ := writeInt s₂ (n 2) w1 (truth widthFits)
  let s₄ := writeInt s₃ (n 3) w64 limit
  let s₅ := writeInt s₄ (n 4) w1 (truth offsetFits)
  let s₆ := writeInt s₅ (n 5) w1 (truth inner)
  let s₇ := writeInt s₆ (n 6) w1 (truth accepted)
  have original (j : Fin 7) (ref : Ref) (mem : ref.name ∈ [addrRef.name, widthRef.name, c.base.name, c.size.name]) :
      n j ≠ ref.name := by
    intro eq
    apply separate j
    change c.names j = ref.name at eq
    simpa only [eq] using mem
  have apart (i j : Fin 7) (h : i ≠ j) : n i ≠ n j := fun eq => h (distinct i j eq)
  have after (s : VeIRCore.State) (i : Fin 7) (w : Width) (x : UInt64) (r : Ref) (k : Width)
      (different : n i ≠ r.name) : (writeInt s (n i) w x).integer k r = s.integer k r :=
    integer_insert_other s _ _ _ r different
  have originalAfter (s : VeIRCore.State) (i : Fin 7) (w : Width) (x : UInt64) (r : Ref)
      (mem : r.name ∈ [addrRef.name, widthRef.name, c.base.name, c.size.name]) :
      (writeInt s (n i) w x).integer w64 r = s.integer w64 r := after s i w x r w64 (original i r mem)
  have addr₁ : s₁.integer w64 addrRef = .ok addr :=
    (originalAfter st 0 _ _ addrRef (by simp)).trans address
  have base₁ : s₁.integer w64 c.base = .ok r.base :=
    (originalAfter st 0 _ _ c.base (by simp)).trans base
  have width₂ : s₂.integer w64 widthRef = .ok width.toUInt64 := by
    rw [show s₂.integer w64 widthRef = s₁.integer w64 widthRef from originalAfter _ 1 _ _ _ (by simp),
      originalAfter st 0 _ _ _ (by simp)]
    exact span
  have size₂ : s₂.integer w64 c.size = .ok r.size.toUInt64 := by
    rw [show s₂.integer w64 c.size = s₁.integer w64 c.size from originalAfter _ 1 _ _ _ (by simp),
      originalAfter st 0 _ _ _ (by simp)]
    exact size
  have width₃ : s₃.integer w64 widthRef = .ok width.toUInt64 :=
    (originalAfter s₂ 2 _ _ widthRef (by simp)).trans width₂
  have size₃ : s₃.integer w64 c.size = .ok r.size.toUInt64 :=
    (originalAfter s₂ 2 _ _ c.size (by simp)).trans size₂
  have off₄ : s₄.integer w64 (VeIR.intRef (n 0)) = .ok off :=
    (after s₃ 3 w64 limit _ w64 (apart 3 0 (by decide))).trans
      ((after s₂ 2 w1 (truth widthFits) _ w64 (apart 2 0 (by decide))).trans
      ((after s₁ 1 w1 (truth present) _ w64 (apart 1 0 (by decide))).trans
        (integer_insert st w64 (VeIR.intRef (n 0)) off rfl)))
  have limit₄ : s₄.integer w64 (VeIR.intRef (n 3)) = .ok limit :=
    integer_insert s₃ w64 (VeIR.intRef (n 3)) limit rfl
  have fits₅ : s₅.integer w1 (VeIR.intRef (n 2) w1) = .ok (truth widthFits) :=
    (after s₄ 4 w1 (truth offsetFits) _ w1 (apart 4 2 (by decide))).trans
      ((after s₃ 3 w64 limit _ w1 (apart 3 2 (by decide))).trans
        (integer_insert s₂ w1 (VeIR.intRef (n 2) w1) _ rfl))
  have offset₅ : s₅.integer w1 (VeIR.intRef (n 4) w1) = .ok (truth offsetFits) :=
    integer_insert s₄ w1 (VeIR.intRef (n 4) w1) _ rfl
  have present₆ : s₆.integer w1 (VeIR.intRef (n 1) w1) = .ok (truth present) :=
    (after s₅ 5 w1 (truth inner) _ w1 (apart 5 1 (by decide))).trans
      ((after s₄ 4 w1 (truth offsetFits) _ w1 (apart 4 1 (by decide))).trans
      ((after s₃ 3 w64 limit _ w1 (apart 3 1 (by decide))).trans
      ((after s₂ 2 w1 (truth widthFits) _ w1 (apart 2 1 (by decide))).trans
        (integer_insert s₁ w1 (VeIR.intRef (n 1) w1) _ rfl))))
  have inner₆ : s₆.integer w1 (VeIR.intRef (n 5) w1) = .ok (truth inner) :=
    integer_insert s₅ w1 (VeIR.intRef (n 5) w1) _ rfl
  have ok₇ : s₇.integer w1 (VeIR.intRef (n 6) w1) = .ok (truth accepted) :=
    integer_insert s₆ w1 (VeIR.intRef (n 6) w1) _ rfl
  have cond : accepted = r.contains addr width := veir_regionDispatch_iff_contains r addr width sizeBound widthBound
  have selected : blocks[if accepted then c.acceptLabel else c.fallback]? = some dest := by simpa only [cond] using found
  have branched : step blocks arity ⟨c.block, 7, s₇⟩ = .ok (.next ⟨dest, 0, s₇⟩) :=
    step_empty_cond rfl rfl ok₇ selected args
  refine ⟨s₇, .next (step_instruction rfl (execBin64 address base))
    (.next (step_instruction rfl (execCmp64 .uge addr₁ base₁))
    (.next (step_instruction rfl (execCmp64 .ule width₂ size₂))
    (.next (step_instruction rfl (execBin64 size₃ width₃))
    (.next (step_instruction rfl (execCmp64 .ule off₄ limit₄))
    (.next (step_instruction rfl (execAnd1 fits₅ offset₅))
    (.next (step_instruction rfl (execAnd1 present₆ inner₆))
    (.next branched (.refl _)))))))), ?_, rfl, ?_⟩
  · exact (after s₆ 6 w1 (truth accepted) _ w64 (apart 6 0 (by decide))).trans
      ((after s₅ 5 w1 (truth inner) _ w64 (apart 5 0 (by decide))).trans
      ((after s₄ 4 w1 (truth offsetFits) _ w64 (apart 4 0 (by decide))).trans off₄))
  · intro key safe
    simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, Std.HashMap.getElem?_insert, show ∀ i, n i ≠ key from safe]

/-- Operands of the accepted-region block. The zero-prefixSize case omits the
    add, as in `VeIR.regionDispatch`. -/
structure RegionAcceptCode where
  dataName : String
  initName : String
  prefixAdd : Option (String × Ref)

def RegionAcceptCode.offsetRef (c : RegionAcceptCode) (g : RegionGuardCode) : Ref :=
  match c.prefixAdd with
  | none => VeIR.intRef (g.names 0)
  | some (name, _) => VeIR.intRef name

def RegionAcceptCode.body (c : RegionAcceptCode) (g : RegionGuardCode) : List Instruction :=
  [.bind c.dataName (.gepDyn .i8 (VeIR.ptrRef s!"%r{g.index}") (VeIR.intRef (g.names 0)))] ++
    (match c.prefixAdd with
    | none => []
    | some (name, arg) => [.bind name (.binop .add w64 (VeIR.intRef (g.names 0)) arg)]) ++
    [.bind c.initName (.gepDyn .i8 (VeIR.ptrRef "%byte_init") (c.offsetRef g))]

def RegionAcceptCode.block (c : RegionAcceptCode) (g : RegionGuardCode) : VeIRCore.Block :=
  ⟨g.acceptLabel, [], c.body g |>.toArray,
    .br ⟨"accessStart", [VeIR.ptrRef c.dataName, VeIR.ptrRef c.initName]⟩⟩

def RegionAcceptCode.writes (c : RegionAcceptCode) : List String :=
  [c.dataName, c.initName, "%resolved", "%resolvedInit"] ++
    (c.prefixAdd.toList.map Prod.fst)

private abbrev writePtr (s : VeIRCore.State) (name : String) (p : Pointer) : VeIRCore.State :=
  {s with values := s.values.insert name (.ptr p)}

private theorem pointerLookup {s : VeIRCore.State} {name : String} {p : Pointer}
    (read : s.pointer (VeIR.ptrRef name) = .ok p) : s.lookup (VeIR.ptrRef name) = .ok (.ptr p) := by
  unfold VeIRCore.State.pointer at read
  cases got : s.lookup (VeIR.ptrRef name) with
  | error e => simp [got, bind, Except.bind] at read
  | ok v => cases v <;> simp_all [bind, Except.bind, pure, Except.pure]

private theorem execGep8 {s : VeIRCore.State} {name base : String} {index : Ref}
    {b : Buffer} {word : UInt64} {a : Allocation}
    (ptr : s.pointer (VeIR.ptrRef base) = .ok ⟨b, 0⟩)
    (read : s.integer w64 index = .ok word) (bound : word.toNat < 2^63)
    (backed : s.memory[b]? = some a) (kind : a.elem = .i8) :
    execInstruction s (.bind name (.gepDyn .i8 (VeIR.ptrRef base) index)) =
      .ok (writePtr s name ⟨b, (word.toNat : Int)⟩) := by
  have h := veir_gep_backingCell s .i8 (VeIR.ptrRef base) index b 0 word a ptr read bound backed kind
  simp only [execInstruction, h, Nat.zero_add, bind, Except.bind, pure, Except.pure]

private theorem accessStart_transfer (blocks : Blocks) (dest : VeIRCore.Block) (s : VeIRCore.State)
    (dataName initName : String) (data init : Pointer)
    (found : blocks["accessStart"]? = some dest)
    (args : dest.args = [VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"])
    (readData : s.pointer (VeIR.ptrRef dataName) = .ok data)
    (readInit : s.pointer (VeIR.ptrRef initName) = .ok init) :
    transfer blocks s ⟨"accessStart", [VeIR.ptrRef dataName, VeIR.ptrRef initName]⟩ =
      .ok ⟨dest, 0, writePtr (writePtr s "%resolved" data) "%resolvedInit" init⟩ := by
  simp only [transfer, found, args, List.mapM_cons, List.mapM_nil, pointerLookup readData, pointerLookup readInit,
    bind, Except.bind, pure, Except.pure]
  rfl

/-- Execute the nonzero flattened-offset add when present, resolve both
    pointers, and transfer them into the real `accessStart` argument slots. -/
theorem veir_region_accept_steps (blocks : Blocks) (arity : Nat) (g : RegionGuardCode)
    (c : RegionAcceptCode) (st : VeIRCore.State) (dest : VeIRCore.Block)
    (off : UInt64) (prefixSize : Nat)
    (found : blocks["accessStart"]? = some dest)
    (args : dest.args = [VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"])
    (offRead : st.integer w64 (VeIR.intRef (g.names 0)) = .ok off)
    (bound : prefixSize + off.toNat < 2^63)
    (distinct : c.dataName ≠ c.initName)
    (dataOff : c.dataName ≠ g.names 0) (dataFlag : c.dataName ≠ "%byte_init")
    (plusReady : match c.prefixAdd with
      | none => prefixSize = 0
      | some (key, ref) => key ≠ c.dataName ∧ key ≠ "%byte_init" ∧
          c.dataName ≠ ref.name ∧ st.integer w64 ref = .ok prefixSize.toUInt64)
    (regionPtr : st.values[s!"%r{g.index}"]? = some (.ptr ⟨.region g.index, 0⟩))
    (initPtr : st.values["%byte_init"]? = some (.ptr ⟨.byteInit, 0⟩))
    (dataAlloc initAlloc : Allocation)
    (dataAt : st.memory[Buffer.region g.index]? = some dataAlloc)
    (dataKind : dataAlloc.elem = .i8) (initAt : st.memory[Buffer.byteInit]? = some initAlloc)
    (initKind : initAlloc.elem = .i8) :
    ∃ fuel next, Steps blocks arity ⟨c.block g, 0, st⟩ fuel ⟨dest, 0, next⟩ ∧
      next.values["%resolved"]? = some (.ptr ⟨.region g.index, (off.toNat : Int)⟩) ∧
      next.values["%resolvedInit"]? = some (.ptr ⟨.byteInit, (prefixSize + off.toNat : Nat)⟩) ∧
      next.memory = st.memory ∧
      ∀ name, name ∉ c.writes → next.values[name]? = st.values[name]? := by
  let data : Pointer := ⟨.region g.index, (off.toNat : Int)⟩
  let init : Pointer := ⟨.byteInit, (prefixSize + off.toNat : Nat)⟩
  let s₁ := writePtr st c.dataName data
  have h₁ : execInstruction st (.bind c.dataName
      (.gepDyn .i8 (VeIR.ptrRef s!"%r{g.index}") (VeIR.intRef (g.names 0)))) = .ok s₁ :=
    execGep8 (runtime_pointer st _ _ regionPtr) offRead (by omega) dataAt dataKind
  have stillOff : s₁.integer w64 (VeIR.intRef (g.names 0)) = .ok off :=
    (integer_insert_other st _ _ _ _ dataOff).trans offRead
  have stillInit : s₁.values["%byte_init"]? = some (.ptr ⟨.byteInit, 0⟩) := by
    simpa [s₁, Std.HashMap.getElem?_insert, dataFlag] using initPtr
  obtain ⟨mid, word, lead, offAt, p, hp, hdata, hmem, hm, frame⟩ :
      ∃ mid word lead,
        mid.integer w64 (c.offsetRef g) = .ok word ∧ word.toNat = prefixSize + off.toNat ∧
        Steps blocks arity ⟨c.block g, 0, st⟩ lead ⟨c.block g, (if c.prefixAdd.isSome then 2 else 1), mid⟩ ∧
        mid.values["%byte_init"]? = some (.ptr ⟨.byteInit, 0⟩) ∧ mid.values[c.dataName]? = some (.ptr data) ∧
        mid.memory = st.memory ∧ (∀ name, name ≠ c.dataName → name ∉ c.prefixAdd.toList.map Prod.fst →
          mid.values[name]? = st.values[name]?) := by
    cases form : c.prefixAdd with
    | none =>
      have eq : prefixSize = 0 := by simpa only [form] using plusReady
      refine ⟨s₁, off, 1, by simpa [RegionAcceptCode.offsetRef, form] using stillOff,
        by simp [eq], ?_, stillInit, by simp [s₁], rfl, ?_⟩
      · exact .next (step_instruction (by simp [RegionAcceptCode.block, RegionAcceptCode.body, form]) h₁) (.refl _)
      · intro name different _
        simp [s₁, Std.HashMap.getElem?_insert, Ne.symm different]
    | some pair =>
      obtain ⟨key, ref⟩ := pair
      have ready : key ≠ c.dataName ∧ key ≠ "%byte_init" ∧ c.dataName ≠ ref.name ∧
          st.integer w64 ref = .ok prefixSize.toUInt64 := by simpa only [form] using plusReady
      let value := off + prefixSize.toUInt64
      let s₂ := writeInt s₁ key w64 value
      have pref : s₁.integer w64 ref = .ok prefixSize.toUInt64 :=
        (integer_insert_other st c.dataName (.ptr data) w64 ref ready.2.2.1).trans ready.2.2.2
      have added : execInstruction s₁ (.bind key (.binop .add w64 (VeIR.intRef (g.names 0)) ref)) = .ok s₂ := by
        simp only [execInstruction, evalOp, stillOff, pref, evalBin, BinOp.isShift, value, s₂,
          show w64.bits = 64 by rfl, runtime_mask64, bind, Except.bind, pure, Except.pure]
        rfl
      refine ⟨s₂, value, 2, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
      · rw [RegionAcceptCode.offsetRef, form]
        exact integer_insert s₁ w64 (VeIR.intRef key) value rfl
      · rw [UInt64.toNat_add, veir_toNat_of_lt (show prefixSize < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · exact .next (step_instruction (by simp [RegionAcceptCode.block, RegionAcceptCode.body, form]) h₁)
          (.next (step_instruction (by simp [RegionAcceptCode.block, RegionAcceptCode.body, form]) added) (.refl _))
      · simpa [s₂, Std.HashMap.getElem?_insert, ready.2.1] using stillInit
      · simp only [s₂, s₁, Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr ready.1,
          beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
      · intro name different other
        have ne : key ≠ name := by simpa [form, eq_comm] using other
        simp [s₂, s₁, Std.HashMap.getElem?_insert, ne, Ne.symm different]
  let tailIndex := if c.prefixAdd.isSome then 2 else 1
  let last := writePtr mid c.initName init
  have hLast : execInstruction mid (.bind c.initName
      (.gepDyn .i8 (VeIR.ptrRef "%byte_init") (c.offsetRef g))) = .ok last := by
    have done := execGep8 (name := c.initName) (runtime_pointer mid _ _ hdata) offAt (p ▸ bound) (hm ▸ initAt) initKind
    simpa only [p] using done
  have instruction : (c.block g).body[tailIndex]? = some (.bind c.initName
      (.gepDyn .i8 (VeIR.ptrRef "%byte_init") (c.offsetRef g))) := by
    cases form : c.prefixAdd <;> simp [tailIndex, RegionAcceptCode.block, RegionAcceptCode.body, form]
  have noMore : (c.block g).body[tailIndex + 1]? = none := by
    cases form : c.prefixAdd <;> simp [tailIndex, RegionAcceptCode.block, RegionAcceptCode.body, form]
  let next := writePtr (writePtr last "%resolved" data) "%resolvedInit" init
  have transferred : transfer blocks last (Edge.mk "accessStart" [VeIR.ptrRef c.dataName, VeIR.ptrRef c.initName]) =
      .ok ⟨dest, 0, next⟩ :=
    accessStart_transfer blocks dest last _ _ data init found args
      (runtime_pointer last _ _ (by simpa [last, Std.HashMap.getElem?_insert, Ne.symm distinct] using hmem))
      (runtime_pointer last _ _ (by simp [last]))
  have edge : step blocks arity ⟨c.block g, tailIndex + 1, last⟩ = .ok (.next ⟨dest, 0, next⟩) := by
    rw [step, noMore]
    change (do return Step.next (← transfer blocks last ⟨"accessStart",
      [VeIR.ptrRef c.dataName, VeIR.ptrRef c.initName]⟩)) = _
    rw [transferred]
    rfl
  refine ⟨lead + 2, next, hp.trans (.next (step_instruction instruction hLast) (.next edge (.refl _))),
    ?_, ?_, hm, ?_⟩
  · simp only [next, Std.HashMap.getElem?_insert]
    rfl
  · simp only [next, Std.HashMap.getElem?_insert]
    rfl
  · intro name safe
    have all : name ≠ c.dataName ∧ name ≠ c.initName ∧ name ≠ "%resolved" ∧ name ≠ "%resolvedInit" ∧
        name ∉ c.prefixAdd.toList.map Prod.fst := by
      simpa [RegionAcceptCode.writes] using safe
    simp only [next, last, Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr (Ne.symm all.2.1),
      beq_eq_false_iff_ne.mpr (Ne.symm all.2.2.1), beq_eq_false_iff_ne.mpr (Ne.symm all.2.2.2.1), Bool.false_eq_true, ite_false]
    exact frame name all.1 all.2.2.2.2

/-- Static shape and dataflow of the region checks in a block map. The
    branches go to the next check in layout order or to the trap block. -/
structure RegionChainCode (setup : VeIR.Output) (layout : MemoryLayout) (blocks : Blocks)
    (guards : Nat → RegionGuardCode) (accepted : Nat → VeIRCore.Block) (trap : VeIRCore.Block) : Prop where
  trapAt : blocks["trap"]? = some trap
  trapArgs : trap.args = []
  index : ∀ i < layout.regions.length, (guards i).index = i
  checkAt : ∀ i < layout.regions.length, blocks[(guards i).checkLabel]? = some (guards i).block
  acceptAt : ∀ i < layout.regions.length, blocks[(guards i).acceptLabel]? = some (accepted i)
  acceptArgs : ∀ i < layout.regions.length, (accepted i).args = []
  fallback : ∀ i < layout.regions.length, (guards i).fallback =
    if i + 1 < layout.regions.length then (guards (i + 1)).checkLabel else "trap"
  distinct : ∀ i < layout.regions.length, ∀ a b, (guards i).names a = (guards i).names b → a = b
  inputNames : ∀ i < layout.regions.length, ∀ j, (guards i).names j ∉
    [addrRef.name, widthRef.name, (guards i).base.name, (guards i).size.name]
  constants : ∀ (i : Nat) (r : MemRegion), layout.regions[i]? = some r →
    EntryConstant setup (guards i).base w64 r.base ∧ EntryConstant setup (guards i).size w64 r.size.toUInt64
  constantNames : ∀ i < layout.regions.length, ∀ j name w word,
    Instruction.bind name (.const w word) ∈ setup.constantDecls.toList → (guards i).names j ≠ name

private def regionStart (layout : MemoryLayout) (guards : Nat → RegionGuardCode)
    (trap : VeIRCore.Block) (i : Nat) : VeIRCore.Block :=
  if i < layout.regions.length then (guards i).block else trap

private theorem drop_region {rs : List MemRegion} {i : Nat} {r : MemRegion}
    (found : rs[i]? = some r) : rs.drop i = r :: rs.drop (i + 1) := by
  have head : (rs.drop i)[0]? = some r := by simpa using found
  rw [← List.drop_drop]
  generalize rs.drop i = rest at head ⊢
  cases rest with
  | nil => cases head
  | cons first rest => cases Option.some.inj head; rfl

/-- Execute the nonempty region chain from the actual `access` block. The
    first accepting block agrees with `List.findIdx?` on the source layout.
    On a miss the only successor is the application trap, with no heap change. -/
theorem veir_region_chain_steps (setup : VeIR.Output) (layout : MemoryLayout) (blocks : Blocks) (arity : Nat)
    (guards : Nat → RegionGuardCode) (accepted : Nat → VeIRCore.Block) (trap : VeIRCore.Block)
    (code : RegionChainCode setup layout blocks guards accepted trap)
    (st : VeIRCore.State) (addr : UInt64) (width : Nat) (nonempty : 0 < layout.regions.length)
    (sizeBound : ∀ r ∈ layout.regions, r.size < 2^64) (widthBound : width < 2^64)
    (address : st.integer w64 addrRef = .ok addr) (span : st.integer w64 widthRef = .ok width.toUInt64)
    (live : ConstantsLive setup st) :
    let access : VeIRCore.Block := ⟨"access", [VeIR.intRef "%address", VeIR.intRef "%data",
      VeIR.intRef "%width", VeIR.intRef "%little", VeIR.intRef "%op", VeIR.intRef "%resume"],
      #[], .br ⟨"region0", []⟩⟩
    let found := layout.regions.findIdx? (·.contains addr width)
    let dest := match found with | none => trap | some i => accepted i
    ∃ fuel next, Steps blocks arity ⟨access, 0, st⟩ fuel ⟨dest, 0, next⟩ ∧
      (∀ i, found = some i → ∃ r, layout.regions[i]? = some r ∧
        next.integer w64 (VeIR.intRef ((guards i).names 0)) = .ok (addr - r.base)) ∧
      next.memory = st.memory ∧ ConstantsLive setup next ∧
      ∀ name, (∀ i < layout.regions.length, ∀ j, (guards i).names j ≠ name) →
        next.values[name]? = st.values[name]? := by
  have go (fuel i : Nat) (remaining : i + fuel = layout.regions.length) (s : VeIRCore.State)
      (atAddr : s.integer w64 addrRef = .ok addr) (atSpan : s.integer w64 widthRef = .ok width.toUInt64)
      (atConstants : ConstantsLive setup s) :
      let found := ((layout.regions.drop i).findIdx? (·.contains addr width)).map (i + ·)
      let dest := match found with | none => trap | some k => accepted k
      ∃ steps next, Steps blocks arity ⟨regionStart layout guards trap i, 0, s⟩ steps ⟨dest, 0, next⟩ ∧
        (∀ k, found = some k → ∃ r, layout.regions[k]? = some r ∧
          next.integer w64 (VeIR.intRef ((guards k).names 0)) = .ok (addr - r.base)) ∧
        next.memory = s.memory ∧ ConstantsLive setup next ∧
        ∀ name, (∀ k < layout.regions.length, ∀ j, (guards k).names j ≠ name) →
          next.values[name]? = s.values[name]? := by
    induction fuel generalizing i s with
    | zero =>
      have iEq : i = layout.regions.length := by omega
      subst i
      simp only [List.drop_length, List.findIdx?_nil, Option.map_none, regionStart, Nat.lt_irrefl, ite_false]
      exact ⟨0, s, .refl _, (by intro k impossible; cases impossible), rfl, atConstants, fun _ _ => rfl⟩
    | succ fuel ih =>
      have hi : i < layout.regions.length := by omega
      let r := layout.regions[i]
      have member : layout.regions[i]? = some r := List.getElem?_eq_getElem hi
      have tail := drop_region member
      let g := guards i
      have refs := code.constants i r member
      have base := refs.1.read atConstants
      have size := refs.2.read atConstants
      have regionSize := sizeBound r (List.getElem_mem hi)
      have preserved s' (safe : ∀ name, (∀ j, g.names j ≠ name) → s'.values[name]? = s.values[name]?) :
          ConstantsLive setup s' := by
        intro name w v h
        have same := safe name (fun j => code.constantNames i hi j name w v h)
        simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, same] using atConstants name w v h
      by_cases hit : r.contains addr width = true
      · have edge : blocks[if r.contains addr width then g.acceptLabel else g.fallback]? = some (accepted i) := by
          simpa only [hit, ite_true] using code.acceptAt i hi
        obtain ⟨s', walked, result, same, frame⟩ := veir_region_guard_steps blocks arity g s r addr width _
          regionSize widthBound (code.distinct i hi) (code.inputNames i hi) atAddr atSpan base size edge (code.acceptArgs i hi)
        simp only [tail, List.findIdx?_cons, hit, ite_true, Option.map_some, Nat.add_zero, regionStart, hi]
        exact ⟨8, s', walked, fun k hk => by cases hk; exact ⟨r, member, result⟩, same,
          preserved s' frame, fun name safe => frame name (safe i hi)⟩
      · have miss : r.contains addr width = false := Bool.eq_false_iff.mpr hit
        let follow := regionStart layout guards trap (i + 1)
        have edge : blocks[if r.contains addr width then g.acceptLabel else g.fallback]? = some follow := by
          by_cases more : i + 1 < layout.regions.length
          · simpa only [miss, Bool.false_eq_true, ite_false, show g.fallback = _ from code.fallback i hi,
              follow, regionStart, more, ite_true] using code.checkAt _ more
          · simpa only [miss, Bool.false_eq_true, ite_false, show g.fallback = _ from code.fallback i hi,
              follow, regionStart, more] using code.trapAt
        have noArgs : follow.args = [] := by
          simp only [follow, regionStart]
          split
          · rfl
          · exact code.trapArgs
        obtain ⟨s', walked, _, same, frame⟩ := veir_region_guard_steps blocks arity g s r addr width _
          regionSize widthBound (code.distinct i hi) (code.inputNames i hi) atAddr atSpan base size edge noArgs
        have stillAddr := frame addrRef.name (fun j eq => code.inputNames i hi j (List.mem_cons.mpr (Or.inl eq)))
        have stillSpan := frame widthRef.name (fun j eq => code.inputNames i hi j (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl eq)))))
        have newAddr : s'.integer w64 addrRef = .ok addr := by
          simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, stillAddr] using atAddr
        have newSpan : s'.integer w64 widthRef = .ok width.toUInt64 := by
          simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, stillSpan] using atSpan
        obtain ⟨steps, next, ran, result, heap, hl, names⟩ := ih (i + 1) (by omega) s' newAddr newSpan (preserved s' frame)
        have offsets : (((layout.regions.drop (i + 1)).findIdx? (·.contains addr width)).map (· + 1)).map (i + ·) =
            ((layout.regions.drop (i + 1)).findIdx? (·.contains addr width)).map (i + 1 + ·) := by
          simp only [Option.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
        simp only [tail, List.findIdx?_cons, miss, Bool.false_eq_true, ite_false, offsets, regionStart, hi]
        exact ⟨8 + steps, next, walked.trans ran, result, heap.trans same, hl,
          fun name safe => (names name safe).trans (frame name (safe i hi))⟩
  have atFirst : blocks["region0"]? = some (guards 0).block := by
    have name : (guards 0).checkLabel = "region0" := by
      rw [RegionGuardCode.checkLabel, code.index 0 nonempty]
      have zeroChar : Nat.digitChar 0 = '0' := Nat.digitChar_eq_zero.mpr rfl
      simp only [Nat.repr_of_lt (by decide : 0 < 10), zeroChar, toString, String.append_singleton]
      apply String.toList_injective
      rw [String.toList_push]
      rfl
    simpa only [name] using code.checkAt 0 nonempty
  have enter := veir_access_region_entry_steps blocks arity st (guards 0).block atFirst rfl
  have ran := go layout.regions.length 0 (Nat.zero_add _) st address span live
  simp only [List.drop_zero, Nat.zero_add, show (fun x : Nat => x) = id from rfl, Option.map_id_fun,
    regionStart, nonempty, ite_true] at ran
  obtain ⟨steps, next, walked, result, same, hl, frame⟩ := ran
  exact ⟨1 + steps, next, enter.trans walked, result, same, hl, frame⟩

/-- Static operands and block shapes for resolving the selected region. -/
structure RegionResolveCode (setup : VeIR.Output) (layout : MemoryLayout) (blocks : Blocks)
    (guards : Nat → RegionGuardCode) (accepts : Nat → RegionAcceptCode) (start : VeIRCore.Block) : Prop where
  startAt : blocks["accessStart"]? = some start
  startArgs : start.args = [VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"]
  distinct : ∀ i < layout.regions.length, (accepts i).dataName ≠ (accepts i).initName
  offsetName : ∀ i < layout.regions.length, (accepts i).dataName ≠ (guards i).names 0
  flagName : ∀ i < layout.regions.length, (accepts i).dataName ≠ "%byte_init"
  offset : ∀ i < layout.regions.length,
    let offset := (layout.regions.take i).foldl (fun size r => size + r.size) 0
    match (accepts i).prefixAdd with
    | none => offset = 0
    | some (key, ref) => key ≠ (accepts i).dataName ∧ key ≠ "%byte_init" ∧
        (accepts i).dataName ≠ ref.name ∧ EntryConstant setup ref w64 offset.toUInt64
  branchRegion : ∀ i < layout.regions.length, ∀ j (k : Nat), (guards i).names j ≠ s!"%r{k}"
  branchInit : ∀ i < layout.regions.length, ∀ j, (guards i).names j ≠ "%byte_init"
  constantNames : ∀ i < layout.regions.length, ∀ name w word,
    Instruction.bind name (.const w word) ∈ setup.constantDecls.toList → name ∉ (accepts i).writes

/-- Dispatch a nonempty layout to the trap or `accessStart`, resolving both
    byte pointers with the layout's exact region and flat offsets. All arena,
    local-init, trace and backing-memory cells survive unchanged. -/
theorem veir_access_resolve_steps (setup : VeIR.Output) (layout : MemoryLayout) (blocks : Blocks) (arity : Nat)
    (guards : Nat → RegionGuardCode) (accepts : Nat → RegionAcceptCode) (start trap : VeIRCore.Block)
    (chain : RegionChainCode setup layout blocks guards (fun i => (accepts i).block (guards i)) trap)
    (resolve : RegionResolveCode setup layout blocks guards accepts start)
    (st : VeIRCore.State) (addr : UInt64) (width : Nat) (nonempty : 0 < layout.regions.length)
    (total : layout.totalSize < 2^63) (pos : 0 < width) (widthBound : width < 2^64)
    (address : st.integer w64 addrRef = .ok addr) (span : st.integer w64 widthRef = .ok width.toUInt64)
    (live : ConstantsLive setup st) (slots firstLocalSlot capacity : Nat)
    (fixed : RuntimeFixed setup layout slots firstLocalSlot capacity st) :
    let access : VeIRCore.Block := ⟨"access", [VeIR.intRef "%address", VeIR.intRef "%data",
      VeIR.intRef "%width", VeIR.intRef "%little", VeIR.intRef "%op", VeIR.intRef "%resume"],
      #[], .br ⟨"region0", []⟩⟩
    let found := layout.regions.findIdx? (·.contains addr width)
    ∃ fuel next, Steps blocks arity ⟨access, 0, st⟩ fuel
      ⟨if found.isSome then start else trap, 0, next⟩ ∧
      (∀ i, found = some i → ∃ r, layout.regions[i]? = some r ∧ r.contains addr width = true ∧
        next.values["%resolved"]? = some (.ptr ⟨.region i, ((addr - r.base).toNat : Int)⟩) ∧
        next.values["%resolvedInit"]? = some (.ptr ⟨.byteInit,
          ((layout.regions.take i).foldl (fun size r => size + r.size) 0 + (addr - r.base).toNat : Nat)⟩)) ∧
      next.memory = st.memory ∧ ConstantsLive setup next ∧
      ∀ name, (∀ i < layout.regions.length, ∀ j, (guards i).names j ≠ name) →
        (∀ i < layout.regions.length, name ∉ (accepts i).writes) → next.values[name]? = st.values[name]? := by
  have sizes (r : MemRegion) (member : r ∈ layout.regions) : r.size < 2^64 := by
    obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp member
    by_cases h : 0 < r.size
    · have bound := regionOffsetWithin layout i r found (r.size - 1) (by omega)
      omega
    · omega
  obtain ⟨fuel, mid, ran, located, heap, hl, frame⟩ := veir_region_chain_steps setup layout blocks arity
    guards (fun i => (accepts i).block (guards i)) trap chain st addr width nonempty sizes widthBound address span live
  dsimp only at ran located ⊢
  cases found : layout.regions.findIdx? (·.contains addr width) with
  | none =>
    rw [found] at ran
    exact ⟨fuel, mid, ran, (by intro i impossible; cases impossible), heap, hl, fun name safe _ => frame name safe⟩
  | some i =>
    rw [found] at ran located
    obtain ⟨r, rAt, off⟩ := located i rfl
    have inside := (List.getElem?_eq_some_iff.mp rAt).1
    have contains : r.contains addr width = true := by
      have h := (List.findIdx?_eq_some_iff_getElem.mp found).2.1
      have same := (List.getElem?_eq_some_iff.mp rAt).2
      simpa only [same] using h
    let flat := (layout.regions.take i).foldl (fun size r => size + r.size) 0
    have offInside : (addr - r.base).toNat < r.size := by
      have h := (Bool.and_eq_true_iff.mp contains).2
      simp only [decide_eq_true_eq] at h
      omega
    have offsetBound : flat + (addr - r.base).toNat < 2^63 :=
      Nat.lt_trans (regionOffsetWithin layout i r rAt _ offInside) total
    obtain ⟨regionPtr, data, dataAt, dataKind, _, _⟩ := fixed.regions i r rAt
    obtain ⟨flags, flagsAt, flagsKind, _, _⟩ := fixed.byteInit
    have regionStill := (frame s!"%r{i}" (fun j hj k => resolve.branchRegion j hj k i)).trans regionPtr
    have initStill := (frame "%byte_init" resolve.branchInit).trans fixed.byteInitPtr
    have dataStill : mid.memory[Buffer.region (guards i).index]? = some data := by
      simpa only [heap, chain.index i inside] using dataAt
    have regionRead : mid.values[s!"%r{(guards i).index}"]? = some (.ptr ⟨.region (guards i).index, 0⟩) := by
      simpa only [chain.index i inside] using regionStill
    have ready : match (accepts i).prefixAdd with
        | none => flat = 0
        | some (key, ref) => key ≠ (accepts i).dataName ∧ key ≠ "%byte_init" ∧
          (accepts i).dataName ≠ ref.name ∧ mid.integer w64 ref = .ok flat.toUInt64 := by
      have h := resolve.offset i inside
      cases form : (accepts i).prefixAdd with
      | none => simpa only [form] using h
      | some pair =>
        obtain ⟨key, ref⟩ := pair
        rw [form] at h
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.read hl⟩
    obtain ⟨extra, next, entered, dataPtr, flagsPtr, heap', names⟩ := veir_region_accept_steps
      blocks arity (guards i) (accepts i) mid start _ flat resolve.startAt resolve.startArgs off offsetBound
      (resolve.distinct i inside) (resolve.offsetName i inside) (resolve.flagName i inside) ready regionRead initStill
      data flags dataStill dataKind (heap ▸ flagsAt) flagsKind
    refine ⟨fuel + extra, next, ran.trans entered, ?_, heap'.trans heap, ?_, ?_⟩
    · intro j h
      cases h
      exact ⟨r, rAt, contains, by simpa only [chain.index i inside] using dataPtr, flagsPtr⟩
    · intro name w word decl
      have same := names name (resolve.constantNames i inside name w word decl)
      simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, same] using hl name w word decl
    · intro name a b
      exact (names name (b i inside)).trans (frame name a)

end Silmaril.Proofs.Machine.BNIL.VeIRSound
