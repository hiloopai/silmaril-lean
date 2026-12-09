module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBase
public import Std.Data.String.ToNat
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBase
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRSimulation
import all Silmaril.Proofs.Machine.BNIL.VeIRMemory
import all Silmaril.Proofs.Machine.BNIL.VeIRWire

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

local instance : LawfulBEq Buffer where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> simp_all [BEq.beq, instBEqBuffer.beq]
  rfl := by
    intro a
    cases a <;> simp [BEq.beq, instBEqBuffer.beq]

private def temporary (n : Nat) : String := s!"%v{n}"

private def protectedAt (n : Nat) (name : String) : Prop :=
  ∀ i, n ≤ i → temporary i ≠ name

private theorem oldTemporary (n : Nat) : protectedAt (n + 1) (temporary n) := by
  intro i after same
  change "%v" ++ i.repr = "%v" ++ n.repr at same
  have lists := congrArg String.toList same
  have repr : i.repr = n.repr := String.toList_inj.mp (by
    simpa only [String.toList_append, List.append_cancel_left_eq] using lists)
  have equal := Nat.repr_injective repr
  omega

private theorem otherPrefix (c : Char) (tail : String) (h : c ≠ 'v') (n : Nat) :
    protectedAt n ("%" ++ String.singleton c ++ tail) := by
  intro i after same
  change "%v" ++ i.repr = "%" ++ String.singleton c ++ tail at same
  have chars := congrArg (fun name : String => name.toList[1]?) same
  simp [String.toList_append] at chars
  exact h chars.symm

private abbrev WordRead (o : VeIR.Output) (s : VeIRCore.State) (r : Ref) (w : Width) (v : UInt64) : Prop :=
  protectedAt o.nextName r.name ∧ s.integer w r = .ok v

private abbrev PointerRead (o : VeIR.Output) (s : VeIRCore.State) (r : Ref) (p : Pointer) : Prop :=
  protectedAt o.nextName r.name ∧ s.pointer r = .ok p

/-- An instruction suffix executed against the current target state. The
    builder and executor agree on the exact appended instructions. -/
private structure LinearExtension (a b : VeIR.Output) (s t : VeIRCore.State) : Prop where
  appended : ∃ (before : VeIR.DraftBlock) (code : Array Instruction),
    a.blocks[a.point]? = some before ∧ before.term = none ∧ b.point = a.point ∧
    b.blocks[a.point]? = some {before with body := before.body ++ code} ∧
    code.toList.foldlM execInstruction s = .ok t
  names : a.nextName ≤ b.nextName
  localBoundary : b.firstLocalSlot = a.firstLocalSlot
  memory : t.memory = s.memory
  preserved : ∀ name, protectedAt a.nextName name → t.values[name]? = s.values[name]?

private theorem LinearExtension.refl (a : VeIR.Output) (s : VeIRCore.State) (h : OpenPoint a) :
    LinearExtension a a s s := by
  obtain ⟨b, found, openBlock⟩ := h
  exact ⟨⟨b, #[], found, openBlock, rfl, by simpa using found, rfl⟩, Nat.le_refl _, rfl, rfl,
    fun _ _ => rfl⟩

private theorem LinearExtension.openPoint {a b : VeIR.Output} {s t : VeIRCore.State}
    (h : LinearExtension a b s t) : OpenPoint b := by
  obtain ⟨before, code, _, ready, hp, hb, _⟩ := h.appended
  refine ⟨{before with body := before.body ++ code}, ?_, ready⟩
  simpa only [hp] using hb

private theorem LinearExtension.trans {a b c : VeIR.Output} {s t u : VeIRCore.State}
    (ab : LinearExtension a b s t) (bc : LinearExtension b c t u) : LinearExtension a c s u := by
  refine ⟨?_, Nat.le_trans ab.names bc.names, bc.localBoundary.trans ab.localBoundary,
    bc.memory.trans ab.memory, fun name h => (bc.preserved name (fun i hi => h i (Nat.le_trans ab.names hi))).trans
      (ab.preserved name h)⟩
  obtain ⟨before, x, placed, opn, p, middle, ranX⟩ := ab.appended
  obtain ⟨inter, y, atInter, _, endPoint, last, ranY⟩ := bc.appended
  rw [p, middle] at atInter
  cases Option.some.inj atInter
  refine ⟨before, x ++ y, placed, opn, endPoint.trans p, ?_, ?_⟩
  · simpa only [p, Array.append_assoc] using last
  · rw [Array.toList_append, List.foldlM_append, ranX]
    exact ranY

private theorem LinearExtension.word {a b : VeIR.Output} {s t : VeIRCore.State} {r : Ref} {w : Width}
    {v : UInt64} (h : LinearExtension a b s t) (read : WordRead a s r w v) : WordRead b t r w v := by
  refine ⟨fun n hn => read.1 n (Nat.le_trans h.names hn), ?_⟩
  simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, h.preserved _ read.1] using read.2

private theorem LinearExtension.ptr {a b : VeIR.Output} {s t : VeIRCore.State} {r : Ref} {p : Pointer}
    (h : LinearExtension a b s t) (read : PointerRead a s r p) : PointerRead b t r p := by
  refine ⟨fun n hn => read.1 n (Nat.le_trans h.names hn), ?_⟩
  simpa only [VeIRCore.State.pointer, VeIRCore.State.lookup, h.preserved _ read.1] using read.2

private def CacheReads (o : VeIR.Output) (s : VeIRCore.State) : Prop :=
  ∀ slot r, o.localValues[slot]? = some r → ∃ v,
    backingCell s .arena slot = some v ∧ WordRead o s r w64 v

/-- A successful read-only emission satisfies its semantic postcondition once
    the final pool of hoisted constants is live. -/
private def Linear {α : Type} (pool : VeIR.Output) (before : VeIR.Output) (state : VeIRCore.State)
    (emit : VeIR.Emit α) (post : α → VeIR.Output → VeIRCore.State → Prop) : Prop :=
  ∀ result after, emit.run before = .ok (result, after) →
    after.constantDecls.toList <+: pool.constantDecls.toList →
    ∃ next, LinearExtension before after state next ∧ ConstantsDeclared after ∧
      CacheReads after next ∧ post result after next

private theorem Linear.bind {α β : Type} {pool a : VeIR.Output} {s : VeIRCore.State}
    {x : VeIR.Emit α} {y : α → VeIR.Emit β}
    {px : α → VeIR.Output → VeIRCore.State → Prop} {py : β → VeIR.Output → VeIRCore.State → Prop}
    (first : Linear pool a s x px) (mono : OpenEmit x) (opened : OpenPoint a)
    (tail : ∀ result b t, LinearExtension a b s t → ConstantsDeclared b → CacheReads b t →
      px result b t → Linear pool b t (y result) py)
    (tailMono : ∀ result, OpenEmit (y result)) :
    Linear pool a s (x >>= y) py := by
  intro result c built ready
  rw [StateT.run_bind] at built
  obtain ⟨⟨arg, b⟩, ranX, ranY⟩ := veir_except_bind_ok built
  obtain ⟨_, hb⟩ := mono _ _ _ opened ranX
  obtain ⟨bc, _⟩ := tailMono arg _ _ _ hb ranY
  obtain ⟨t, ab, declared, cache, middle⟩ := first _ _ ranX (bc.constants.trans ready)
  obtain ⟨u, execTail, hd, hc, last⟩ := tail arg b t ab declared cache middle _ _ ranY ready
  exact ⟨u, ab.trans execTail, hd, hc, last⟩

private theorem Linear.pure {α : Type} {pool a : VeIR.Output} {s : VeIRCore.State}
    {post : α → VeIR.Output → VeIRCore.State → Prop} (result : α)
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (holds : post result a s) : Linear pool a s (pure result) post := by
  intro x t run _
  cases Except.ok.inj run
  exact ⟨s, .refl _ _ opened, declared, cache, holds⟩

private theorem LinearExtension.cache {a b : VeIR.Output} {s t : VeIRCore.State}
    (h : LinearExtension a b s t) (same : b.localValues = a.localValues)
    (cache : CacheReads a s) : CacheReads b t := by
  intro slot r mapped
  obtain ⟨v, cell, read⟩ := cache slot r (by simpa only [same] using mapped)
  exact ⟨v, by simpa only [backingCell, h.memory] using cell, h.word read⟩

private theorem linearInst {pool a : VeIR.Output} {s : VeIRCore.State}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (op : Op) (v : Value) (eval : evalOp s op = .ok (v, s)) (typed : op.resultType = v.ty) :
    Linear pool a s (VeIR.inst op) fun r b t =>
      protectedAt b.nextName r.name ∧ t.lookup r = .ok v := by
  intro r b built _
  rw [veir_inst] at built
  cases Except.ok.inj built
  let t : VeIRCore.State := {s with values := s.values.insert (temporary a.nextName) v}
  obtain ⟨draft, found, opn⟩ := opened
  let out : VeIR.Output := {a with nextName := a.nextName + 1, blocks := a.blocks.modify a.point fun b =>
    {b with body := b.body.push (.bind (temporary a.nextName) op)}}
  have ext : LinearExtension a out s t := by
    refine ⟨⟨draft, #[.bind (temporary a.nextName) op], found, opn, rfl, ?_, ?_⟩,
      Nat.le_succ _, rfl, rfl, ?_⟩
    · simp [out, Array.getElem?_modify, found]
    · simp [List.foldlM, execInstruction, eval, bind, Except.bind, pure, Except.pure, t]
    · intro name safe
      simp [t, Std.HashMap.getElem?_insert, safe _ (Nat.le_refl _)]
  refine ⟨t, ext, declared, ext.cache rfl cache, oldTemporary a.nextName, ?_⟩
  have cell : t.values[temporary a.nextName]? = some v := by simp [t]
  change t.lookup ⟨temporary a.nextName, op.resultType⟩ = _
  simp [VeIRCore.State.lookup, cell, typed, pure, Except.pure]

private theorem linearWordInst {pool a : VeIR.Output} {s : VeIRCore.State}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (op : Op) (w : Width) (v : UInt64) (eval : evalOp s op = .ok (.int w v, s))
    (typed : op.resultType = .int w) :
    Linear pool a s (VeIR.inst op) fun r b t => WordRead b t r w v := by
  intro r b built ready
  obtain ⟨t, ext, dec, cached, safe, value⟩ := linearInst opened declared cache op (.int w v) eval typed r b built ready
  refine ⟨t, ext, dec, cached, safe, ?_⟩
  simp [VeIRCore.State.integer, value, bind, Except.bind, pure, Except.pure]

private theorem linearPtrInst {pool a : VeIR.Output} {s : VeIRCore.State}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (op : Op) (p : Pointer) (eval : evalOp s op = .ok (.ptr p, s)) (typed : op.resultType = .ptr) :
    Linear pool a s (VeIR.inst op) fun r b t => PointerRead b t r p := by
  intro r b built ready
  obtain ⟨t, ext, dec, cached, safe, value⟩ := linearInst opened declared cache op (.ptr p) eval typed r b built ready
  refine ⟨t, ext, dec, cached, safe, ?_⟩
  simp [VeIRCore.State.pointer, value, bind, Except.bind, pure, Except.pure]

private theorem linearConst {pool a : VeIR.Output} {s : VeIRCore.State}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (live : ConstantsLive pool s)
    (separate : ∀ name w v, Instruction.bind name (.const w v) ∈ pool.constantDecls.toList →
      protectedAt 0 name)
    (w : Width) (word : UInt64) :
    Linear pool a s (VeIR.constant word w.bits) fun r b t => WordRead b t r w (mask w.bits word) := by
  intro r b built ready
  have remains := veir_constant_blocks _ _ _ _ _ built
  obtain ⟨monotone, _⟩ := veir_constant_mono word w.bits a r b opened built
  obtain ⟨poolDeclared, cached⟩ := veir_constant_declared a b w.bits word r declared built
  obtain ⟨width, same, typed, decl⟩ := poolDeclared _ _ _ cached
  have weq : width = w := by cases width; cases w; simp_all
  subst width
  have inPool := ready.sublist.subset decl
  have internals : b.firstLocalSlot = a.firstLocalSlot ∧ b.localValues = a.localValues := by
    unfold VeIR.constant at built
    rw [StateT.run_bind, StateT.run_get] at built
    simp only [pure_bind] at built
    split at built
    · cases Except.ok.inj built; exact ⟨rfl, rfl⟩
    · have valid : Width.checked w.bits = .ok w := by
        cases w with
        | mk bits pos le => simp [Width.checked, pos, le]
      rw [valid] at built
      cases Except.ok.inj built
      exact ⟨rfl, rfl⟩
  obtain ⟨draft, found, opn⟩ := opened
  have ext : LinearExtension a b s s :=
    ⟨⟨draft, #[], found, opn, remains.2, by simpa [remains.1] using found, rfl⟩,
      monotone.nextName, internals.1, rfl, fun _ _ => rfl⟩
  have hasValue := live _ _ _ inPool
  have idempotent : mask w.bits (mask w.bits word) = mask w.bits word :=
    veir_mask_small _ _ (veir_mask_bound _ _)
  refine ⟨s, ext, poolDeclared, ext.cache internals.2 cache, fun i _ => separate _ _ _ inPool i (Nat.zero_le _), ?_⟩
  cases r
  cases typed
  rwa [idempotent] at hasValue

@[expose] def RuntimePoolNames (pool : VeIR.Output) : Prop :=
  ∀ name w v, Instruction.bind name (.const w v) ∈ pool.constantDecls.toList →
    ∀ i : Nat, s!"%v{i}" ≠ name

private theorem LinearExtension.constants {pool a b : VeIR.Output} {s t : VeIRCore.State}
    (h : LinearExtension a b s t) (live : ConstantsLive pool s) (names : RuntimePoolNames pool) :
    ConstantsLive pool t := by
  intro name w word decl
  have unchanged := h.preserved name (fun i _ => names _ _ _ decl i)
  simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, unchanged] using live _ _ _ decl

private theorem LinearExtension.fixed {pool a b : VeIR.Output} {s t : VeIRCore.State}
    {layout : MemoryLayout} {slots firstLocalSlot capacity : Nat}
    (h : LinearExtension a b s t) (fixed : RuntimeFixed pool layout slots firstLocalSlot capacity s) :
    RuntimeFixed pool layout slots firstLocalSlot capacity t := by
  have field (c : Char) (rest : String) (other : c ≠ 'v') :=
    h.preserved _ (otherPrefix c rest other a.nextName)
  have slotName (i : Nat) : t.values[s!"%slot{i}"]? = s.values[s!"%slot{i}"]? := by
    change t.values["%slot" ++ toString i]? = s.values["%slot" ++ toString i]?
    rw [show "%slot" = "%" ++ String.singleton 's' ++ "lot" by decide, String.append_assoc]
    exact field 's' ("lot" ++ toString i) (by decide)
  have initName (i : Nat) : t.values[s!"%slot_init{i}"]? = s.values[s!"%slot_init{i}"]? := by
    change t.values["%slot_init" ++ toString i]? = s.values["%slot_init" ++ toString i]?
    rw [show "%slot_init" = "%" ++ String.singleton 's' ++ "lot_init" by decide, String.append_assoc]
    exact field 's' ("lot_init" ++ toString i) (by decide)
  have regionName (i : Nat) : t.values[s!"%r{i}"]? = s.values[s!"%r{i}"]? :=
    field 'r' (toString i) (by decide)
  refine ⟨(field 'a' "rena" (by decide)).trans fixed.arenaPtr, ?_,
    (field 'l' "ocal_init" (by decide)).trans fixed.localInitPtr, ?_, ?_,
    (field 't' "race" (by decide)).trans fixed.tracePtr, ?_,
    (field 'b' "yte_init" (by decide)).trans fixed.byteInitPtr, ?_, ?_⟩
  · obtain ⟨alloc, lookup, ty, size, cells⟩ := fixed.arena
    refine ⟨alloc, h.memory ▸ lookup, ty, size, fun i hi => ?_⟩
    rw [slotName]
    exact cells i hi
  · rw [h.memory]; exact fixed.localInit
  · intro i lo hi
    rw [initName]; exact fixed.localInitSlots i lo hi
  · rw [h.memory]; exact fixed.trace
  · rw [h.memory]; exact fixed.byteInit
  · intro i r selected
    rw [regionName, h.memory]
    exact fixed.regions _ _ selected

private theorem linearCacheInsert {pool a : VeIR.Output} {s : VeIRCore.State}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (slot : Nat) (r : Ref) (word : UInt64) (cell : backingCell s .arena slot = some word)
    (read : WordRead a s r w64 word) :
    Linear pool a s (do
      modify fun o => {o with localValues := o.localValues.insert slot r}
      pure r) fun ref b t => WordRead b t ref w64 word := by
  intro ref b run _
  cases Except.ok.inj run
  obtain ⟨draft, found, opn⟩ := opened
  refine ⟨s, ⟨⟨draft, #[], found, opn, rfl, by simpa using found, rfl⟩,
    Nat.le_refl _, rfl, rfl, fun _ _ => rfl⟩, declared, ?_, read⟩
  intro i value mapped
  change (a.localValues.insert slot r)[i]? = some value at mapped
  by_cases eq : slot = i
  · subst i
    simp only [Std.HashMap.getElem?_insert, beq_self_eq_true, ite_true, Option.some.injEq] at mapped
    subst value
    exact ⟨word, cell, read⟩
  · simp only [Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, ite_false] at mapped
    exact cache _ _ mapped

private theorem linearReadLocal {pool a : VeIR.Output} {s : VeIRCore.State}
    {layout : MemoryLayout} {slots firstLocalSlot capacity : Nat}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (fixed : RuntimeFixed pool layout slots firstLocalSlot capacity s)
    (slot : Nat) (reserved : slot < a.firstLocalSlot) (bound : slot < slots)
    (word : UInt64) (cell : backingCell s .arena slot = some word) :
    Linear pool a s (VeIR.readLocal slot) fun r b t => WordRead b t r w64 word := by
  let ptr := VeIR.ptrRef s!"%slot{slot}"
  let save := fun value : Ref => (do
    modify fun o => {o with localValues := o.localValues.insert slot value}
    pure value : VeIR.Emit Ref)
  by_cases hit : ∃ r, a.localValues[slot]? = some r
  · obtain ⟨r, hr⟩ := hit
    obtain ⟨stored, hs, read⟩ := cache slot r hr
    rw [cell] at hs
    cases Option.some.inj hs
    intro x b built ready
    rw [veir_readLocal_cacheHit _ _ _ hr] at built
    cases Except.ok.inj built
    exact ⟨s, .refl _ _ opened, declared, cache, read⟩
  · have noHit : a.localValues[slot]? = none := by
      cases h : a.localValues[slot]? with
      | none => rfl
      | some r => exact False.elim (hit ⟨r, h⟩)
    have sameRun : ∀ before, before = a → (VeIR.readLocal slot).run before =
        (VeIR.load ptr >>= save).run before := by
      intro before eq
      subst before
      rw [VeIR.readLocal, StateT.run_bind, StateT.run_get]
      simp only [pure_bind, noHit]
      rw [StateT.run_bind, StateT.run_get]
      simp only [pure_bind, ge_iff_le, Nat.not_le_of_lt reserved, ite_false]
      rfl
    let op := Op.load .i64 ptr
    have loaded : Linear pool a s (VeIR.load ptr) (fun r b t => WordRead b t r w64 word) :=
      linearWordInst opened declared cache op w64 word (veir_runtime_read_slot fixed slot bound word cell) rfl
    have composed : Linear pool a s (VeIR.load ptr >>= save) (fun r b t => WordRead b t r w64 word) := by
      refine Linear.bind loaded (openLoad _ _) opened (fun r b t ext hd hc read => ?_) ?_
      · exact linearCacheInsert ext.openPoint hd hc slot r word (by simpa only [backingCell, ext.memory] using cell) read
      · intro r
        exact openThen (openCache (fun values => values.insert slot r)) fun _ => openPure _
    intro r b built ready
    rw [sameRun a rfl] at built
    exact composed _ _ built ready

private theorem linearLoad {pool a : VeIR.Output} {s : VeIRCore.State}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (elem : Element) (ref : Ref) (buffer : Buffer) (index : Nat) (alloc : Allocation) (word : UInt64)
    (resolved : PointerRead a s ref ⟨buffer, (index : Int)⟩)
    (backed : s.memory[buffer]? = some alloc) (kind : alloc.elem = elem) (bound : index < alloc.size)
    (value : backingCell s buffer index = some word) :
    Linear pool a s (VeIR.load ref elem) fun r b t => WordRead b t r elem.width word := by
  have evaluated := veir_load_backingCell s ref elem buffer index alloc resolved.2 backed kind bound
  rw [value] at evaluated
  exact linearWordInst opened declared cache _ _ _ evaluated rfl

private theorem linearGep {pool a : VeIR.Output} {s : VeIRCore.State}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (live : ConstantsLive pool s) (names : RuntimePoolNames pool)
    (elem : Element) (ref : Ref) (buffer : Buffer) (index : Nat) (alloc : Allocation)
    (resolved : PointerRead a s ref ⟨buffer, 0⟩)
    (backed : s.memory[buffer]? = some alloc) (kind : alloc.elem = elem) (fits : index < 2^63) :
    Linear pool a s (VeIR.gep ref elem index) fun r b t => PointerRead b t r ⟨buffer, (index : Int)⟩ := by
  unfold VeIR.gep VeIR.gepOp
  by_cases short : index < 2^31
  · simp only [short, ite_true, pure_bind]
    have evaluate : evalOp s (.gepConst elem ref index) = .ok (.ptr ⟨buffer, (index : Int)⟩, s) := by
      simp [evalOp, short, resolved.2, allocation, backed, kind, bind, Except.bind, pure, Except.pure]
    exact linearPtrInst opened declared cache _ _ evaluate rfl
  · simp only [short, ite_false]
    simp only [bind_assoc, pure_bind]
    have lit : Linear pool a s (VeIR.lit index) (fun r b t => WordRead b t r w64 index.toUInt64) := by
      simpa only [VeIR.lit, show w64.bits = 64 by rfl, runtime_mask64] using (linearConst opened declared cache live (fun n w v h i _ => names n w v h i)
        w64 index.toUInt64)
    refine Linear.bind lit (veir_constant_mono _ _) opened (fun r b t ext hd hc value => ?_)
      (fun _ => veir_inst_mono _)
    have nat := veir_toNat_of_lt (show index < 2^64 by omega)
    have evaluated := veir_gep_backingCell t elem ref r buffer 0 index.toUInt64 alloc (ext.ptr resolved).2
      value.2 (by simpa only [nat] using fits) (by simpa only [ext.memory] using backed) kind
    rw [nat, Nat.zero_add] at evaluated
    exact linearPtrInst ext.openPoint hd hc _ _ evaluated rfl

private theorem openLoadAt (elem : Element) (base : Ref) (i : Nat) :
    OpenEmit (do VeIR.load (← VeIR.gep base elem i) elem) :=
  openThen (openGep _ _ _) fun _ => openLoad _ _

private theorem linearLoadAt {pool a : VeIR.Output} {s : VeIRCore.State}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (live : ConstantsLive pool s) (names : RuntimePoolNames pool)
    (elem : Element) (ref : Ref) (buffer : Buffer) (index : Nat) (alloc : Allocation) (word : UInt64)
    (resolved : PointerRead a s ref ⟨buffer, 0⟩)
    (backed : s.memory[buffer]? = some alloc) (kind : alloc.elem = elem)
    (fits : index < 2^63) (bound : index < alloc.size) (value : backingCell s buffer index = some word) :
    Linear pool a s (do VeIR.load (← VeIR.gep ref elem index) elem) fun r b t => WordRead b t r elem.width word := by
  refine Linear.bind (linearGep opened declared cache live names elem ref buffer index alloc resolved backed kind fits)
    (openGep _ _ _) opened (fun r b t ext hd hc pointer => ?_) (fun _ => openLoad _ _)
  exact linearLoad ext.openPoint hd hc elem r buffer index alloc word pointer
    (by simpa only [ext.memory] using backed) kind bound (by simpa only [backingCell, ext.memory] using value)

private theorem linearCmpEq8 {pool a : VeIR.Output} {s : VeIRCore.State}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (left right : Ref) (x y : UInt64) (lx : s.integer w8 left = .ok x) (ry : s.integer w8 right = .ok y) :
    Linear pool a s (VeIR.cmp .eq left right 8) fun r b t => WordRead b t r w1 (truth (x == y)) := by
  apply linearWordInst opened declared cache (.icmp .eq w8 left right) w1 _ _ rfl
  simp [evalOp, lx, ry, evalPred, bind, Except.bind, pure, Except.pure]

private theorem linearZextByte {pool a : VeIR.Output} {s : VeIRCore.State}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (ref : Ref) (word : UInt64) (read : s.integer w8 ref = .ok word) :
    Linear pool a s (VeIR.convert ref 8 64) fun r b t => WordRead b t r w64 word := by
  apply linearWordInst opened declared cache (.zext w8 w64 ref) w64 _ _ rfl
  simp [evalOp, read, show w8.bits < w64.bits by decide, bind, Except.bind, pure, Except.pure]

private theorem linearSelect64 {pool a : VeIR.Output} {s : VeIRCore.State}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (cond yes no : Ref) (b : Bool) (x y : UInt64)
    (test : s.integer w1 cond = .ok (truth b)) (left : s.integer w64 yes = .ok x)
    (right : s.integer w64 no = .ok y) :
    Linear pool a s (VeIR.select cond yes no) fun r out st => WordRead out st r w64 (if b then x else y) := by
  apply linearWordInst opened declared cache (.select cond yes no w64) w64 _ _ rfl
  cases b <;> simp [evalOp, test, left, right, truth, bind, Except.bind, pure, Except.pure]

private abbrev snapshotByteEmit (region off flat : Nat) : VeIR.Emit Ref :=
  (do VeIR.load (← VeIR.gep (VeIR.ptrRef s!"%r{region}") .i8 off) .i8) >>= fun value =>
  (do VeIR.load (← VeIR.gep (VeIR.ptrRef "%byte_init") .i8 flat) .i8) >>= fun initialized =>
  VeIR.constant 1 8 >>= fun one => VeIR.cmp .eq initialized one 8 >>= fun present =>
  VeIR.convert value 8 64 >>= fun byte => VeIR.lit 256 >>= fun sentinel =>
  VeIR.select present byte sentinel

private theorem openSnapshotByte (region off flat : Nat) : OpenEmit (snapshotByteEmit region off flat) :=
  openThen (openLoadAt _ _ _) fun _ => openThen (openLoadAt _ _ _) fun _ =>
    openThen (veir_constant_mono _ _) fun _ => openThen (openCmp _ _ _ _) fun _ =>
    openThen (openConvert _ _ _ _) fun _ => openThen (veir_constant_mono _ _) fun _ => openSelect _ _ _ _

private theorem linearSnapshotByte {pool a : VeIR.Output} {s : VeIRCore.State}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (live : ConstantsLive pool s) (names : RuntimePoolNames pool)
    {layout : MemoryLayout} {slots firstLocalSlot capacity : Nat}
    (fixed : RuntimeFixed pool layout slots firstLocalSlot capacity s)
    (region : Nat) (r : MemRegion) (selected : layout.regions[region]? = some r)
    (off flat : Nat) (within : off < r.size) (flatBound : flat < layout.totalSize)
    (limit : layout.totalSize < 2^63) (word flag : UInt64)
    (data : backingCell s (.region region) off = some word)
    (init : backingCell s .byteInit flat = some flag) :
    Linear pool a s (snapshotByteEmit region off flat) fun ref b t =>
      WordRead b t ref w64 (if flag == 1 then word else 256) := by
  have regionSize : r.size ≤ layout.totalSize := by
    have mem := List.mem_of_getElem? selected
    rw [MemoryLayout.totalSize, regionSizes_fold, Nat.zero_add]
    obtain ⟨before, after, split⟩ := List.append_of_mem mem
    rw [split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega
  obtain ⟨rp, ar, backed, kind, size, _⟩ := fixed.regions region r selected
  obtain ⟨ai, initBack, initKind, initSize, _⟩ := fixed.byteInit
  let regionPtr := VeIR.ptrRef s!"%r{region}"
  let flagPtr := VeIR.ptrRef "%byte_init"
  have rptr : PointerRead a s regionPtr ⟨.region region, 0⟩ :=
    ⟨otherPrefix 'r' (toString region) (by decide) _, runtime_pointer s _ _ rp⟩
  have iptr : PointerRead a s flagPtr ⟨.byteInit, 0⟩ :=
    ⟨otherPrefix 'b' "yte_init" (by decide) _, runtime_pointer s _ _ fixed.byteInitPtr⟩
  change Linear pool a s ((do VeIR.load (← VeIR.gep regionPtr .i8 off) .i8) >>= fun value =>
    (do VeIR.load (← VeIR.gep flagPtr .i8 flat) .i8) >>= fun initialized =>
    VeIR.constant 1 8 >>= fun one => VeIR.cmp .eq initialized one 8 >>= fun present =>
    VeIR.convert value 8 64 >>= fun byte => VeIR.lit 256 >>= fun sentinel =>
    VeIR.select present byte sentinel) _
  refine Linear.bind (linearLoadAt opened declared cache live names .i8 regionPtr (.region region)
    off ar word rptr backed kind (by omega) (size ▸ within) data)
    (openLoadAt _ _ _) opened (fun value b t ext hd hc valueRead => ?_) (fun _ => ?_)
  · refine Linear.bind (linearLoadAt ext.openPoint hd hc (ext.constants live names) names .i8 flagPtr .byteInit
      flat ai flag (ext.ptr iptr) (by simpa only [ext.memory] using initBack) initKind (by omega)
      (by rw [initSize]; omega) (by simpa only [backingCell, ext.memory] using init)) (openLoadAt _ _ _) ext.openPoint
      (fun initialized c u et hd hc flagRead => ?_) (fun _ => ?_)
    · have ext' := ext.trans et
      have one : Linear pool c u (VeIR.constant 1 8) (fun r out st => WordRead out st r w8 1) :=
        linearConst et.openPoint hd hc (ext'.constants live names) (fun n w v h i _ => names n w v h i) w8 1
      refine Linear.bind one (veir_constant_mono _ _) et.openPoint (fun one d v eo hd hc oneRead => ?_) (fun _ => ?_)
      · have compare := linearCmpEq8 (pool := pool) eo.openPoint hd hc initialized one flag 1
          (eo.word flagRead).2 oneRead.2
        refine Linear.bind compare (openCmp _ _ _ _) eo.openPoint (fun present e x ec hd hc test => ?_) (fun _ => ?_)
        · have byte := linearZextByte (pool := pool) ec.openPoint hd hc value word
            (ec.word (eo.word (et.word valueRead))).2
          refine Linear.bind byte (openConvert _ _ _ _) ec.openPoint (fun data f y ed hd hc dataRead => ?_) (fun _ => ?_)
          · have total := ext'.trans (eo.trans (ec.trans ed))
            have sentinel : Linear pool f y (VeIR.lit 256) (fun r bo st => WordRead bo st r w64 256) :=
              linearConst ed.openPoint hd hc (total.constants live names) (fun n w v h i _ => names n w v h i) w64 256
            exact Linear.bind sentinel (veir_constant_mono _ _) ed.openPoint
              (fun sentinel _ _ es hd hc read => linearSelect64 es.openPoint hd hc present data sentinel (flag == 1)
                word 256 (es.word (ed.word test)).2 (es.word dataRead).2 read.2) (fun _ => openSelect _ _ _ _)
          · exact openThen (veir_constant_mono _ _) fun _ => openSelect _ _ _ _
        · exact openThen (openConvert _ _ _ _) fun _ => openThen (veir_constant_mono _ _) fun _ => openSelect _ _ _ _
      · exact openThen (openCmp _ _ _ _) fun _ => openThen (openConvert _ _ _ _) fun _ =>
          openThen (veir_constant_mono _ _) fun _ => openSelect _ _ _ _
    · exact openThen (veir_constant_mono _ _) fun _ => openThen (openCmp _ _ _ _) fun _ =>
        openThen (openConvert _ _ _ _) fun _ => openThen (veir_constant_mono _ _) fun _ => openSelect _ _ _ _
  · exact openThen (openLoadAt _ _ _) fun _ => openThen (veir_constant_mono _ _) fun _ =>
      openThen (openCmp _ _ _ _) fun _ => openThen (openConvert _ _ _ _) fun _ =>
      openThen (veir_constant_mono _ _) fun _ => openSelect _ _ _ _

private inductive ReadWords (o : VeIR.Output) (s : VeIRCore.State) : List Ref → List UInt64 → Prop
  | nil : ReadWords o s [] []
  | cons {r : Ref} {v : UInt64} {rs : List Ref} {vs : List UInt64} :
      WordRead o s r w64 v → ReadWords o s rs vs → ReadWords o s (r :: rs) (v :: vs)

private theorem ReadWords.length {o : VeIR.Output} {s : VeIRCore.State} {refs : List Ref} {words : List UInt64}
    (h : ReadWords o s refs words) : refs.length = words.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem ReadWords.mapM {o : VeIR.Output} {s : VeIRCore.State} {refs : List Ref} {words : List UInt64}
    (h : ReadWords o s refs words) : refs.mapM (s.integer w64) = .ok words := by
  induction h with
  | nil => rfl
  | cons read _ ih => rw [List.mapM_cons, read.2, ih]; rfl

private theorem ReadWords.append {o : VeIR.Output} {s : VeIRCore.State} {refs more : List Ref}
    {words tail : List UInt64} (h : ReadWords o s refs words) (extra : ReadWords o s more tail) :
    ReadWords o s (refs ++ more) (words ++ tail) := by
  induction h with
  | nil => exact extra
  | cons read _ ih => exact .cons read ih

private theorem LinearExtension.words {a b : VeIR.Output} {s t : VeIRCore.State}
    {refs : List Ref} {words : List UInt64} (h : LinearExtension a b s t) (read : ReadWords a s refs words) :
    ReadWords b t refs words := by
  induction read with
  | nil => exact .nil
  | cons head _ ih => exact .cons (h.word head) ih

private theorem linearMapWords {γ : Type} {pool a : VeIR.Output} {s : VeIRCore.State}
    (items : List γ) (emit : γ → VeIR.Emit Ref) (value : γ → UInt64)
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (mono : ∀ i, OpenEmit (emit i))
    (sim : ∀ i ∈ items, ∀ b t, LinearExtension a b s t → ConstantsDeclared b → CacheReads b t →
      Linear pool b t (emit i) fun r out st => WordRead out st r w64 (value i)) :
    Linear pool a s (items.mapM emit) (fun refs b t => ReadWords b t refs (items.map value)) := by
  induction items generalizing a s with
  | nil => exact Linear.pure [] opened declared cache .nil
  | cons item items ih =>
    rw [List.mapM_cons]
    refine Linear.bind (sim item List.mem_cons_self a s (.refl _ _ opened) declared cache)
      (mono item) opened (fun ref b t e hd hc read => ?_) (fun _ => ?_)
    · refine Linear.bind (ih e.openPoint hd hc (fun i hi c u e' =>
        sim i (List.mem_cons_of_mem _ hi) c u (e.trans e')))
        (openListMapM _ _ mono) e.openPoint
        (fun refs _ _ e' hd hc reads => Linear.pure _ e'.openPoint hd hc (.cons (e'.word read) reads))
        (fun _ => openPure _)
    · exact openThen (openListMapM _ _ mono) fun _ => openPure _

private theorem linearFor {γ α β : Type} {pool a : VeIR.Output} {s : VeIRCore.State}
    (items : List γ) (body : γ → α → VeIR.Emit (ForInStep α))
    (update : β → γ → β) (inv : List γ → α → β → VeIR.Output → VeIRCore.State → Prop)
    (acc : α) (ghost : β) (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (holds : inv items acc ghost a s)
    (mono : ∀ i x, OpenEmit (body i x))
    (sim : ∀ i ∈ items, ∀ rest x g b t, LinearExtension a b s t → ConstantsDeclared b → CacheReads b t →
      inv (i :: rest) x g b t → Linear pool b t (body i x) (fun res c u =>
        ∃ next, res = .yield next ∧ inv rest next (update g i) c u)) :
    Linear pool a s (forIn items acc body) (fun next b t => inv [] next (items.foldl update ghost) b t) := by
  induction items generalizing acc ghost a s with
  | nil => exact Linear.pure acc opened declared cache holds
  | cons item items ih =>
    rw [List.forIn_cons]
    refine Linear.bind (sim item List.mem_cons_self items acc ghost a s (.refl _ _ opened) declared cache holds)
      (mono item acc) opened (fun status b t ext hd hc step => ?_) (fun res => ?_)
    · obtain ⟨next, rfl, hi⟩ := step
      exact ih next (update ghost item) ext.openPoint hd hc hi
        (fun i hi xs x g c u e' => sim i (List.mem_cons_of_mem _ hi) xs x g c u (ext.trans e'))
    · cases res with
      | done x => exact openPure _
      | yield x => exact openListLoop _ _ _ mono

private def exitCell (s : VeIRCore.State) (buffer : Buffer) (i : Nat) : UInt64 :=
  (backingCell s buffer i).getD 0

private theorem exitCell_isSome {s : VeIRCore.State} {buffer : Buffer} {i : Nat} {alloc : Allocation}
    (allocated : s.memory[buffer]? = some alloc) (initialized : (alloc.cells[i]?).isSome = true) :
    backingCell s buffer i = some (exitCell s buffer i) := by
  obtain ⟨word, found⟩ := Option.isSome_iff_exists.mp initialized
  simp [exitCell, backingCell, allocated, found]

private def exitByte (s : VeIRCore.State) (region off flat : Nat) : UInt64 :=
  if exitCell s .byteInit flat == 1 then exitCell s (.region region) off else 256

private def snapshotPush (s : VeIRCore.State) (region : Nat) (words : List UInt64) (off : Nat) : List UInt64 :=
  words ++ [exitByte s region off words.length]

private abbrev snapshotPushEmit (region off : Nat) (refs : Array Ref) : VeIR.Emit (ForInStep (Array Ref)) :=
  snapshotByteEmit region off refs.size >>= fun value => pure (.yield (refs.push value))

private theorem openSnapshotPush (region off : Nat) (refs : Array Ref) : OpenEmit (snapshotPushEmit region off refs) :=
  openThen (openSnapshotByte _ _ _) fun _ => openPure _

private theorem snapshotPushLength (s : VeIRCore.State) (region : Nat) (offs : List Nat) (words : List UInt64) :
    (offs.foldl (snapshotPush s region) words).length = words.length + offs.length := by
  induction offs generalizing words with
  | nil => simp
  | cons off tail ih => simp [ih, snapshotPush]; omega

private theorem linearSnapshotRegion {pool a : VeIR.Output} {s : VeIRCore.State}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (live : ConstantsLive pool s) (names : RuntimePoolNames pool) {layout : MemoryLayout}
    {slots firstLocalSlot capacity : Nat} (fixed : RuntimeFixed pool layout slots firstLocalSlot capacity s)
    (region : Nat) (r : MemRegion) (selected : layout.regions[region]? = some r)
    (limit : layout.totalSize < 2^63) (offs : List Nat) (inRange : ∀ off ∈ offs, off < r.size)
    (refs : Array Ref) (words : List UInt64) (read : ReadWords a s refs.toList words)
    (space : words.length + offs.length ≤ layout.totalSize) :
    Linear pool a s (forIn offs refs (snapshotPushEmit region)) fun output b t =>
      ReadWords b t output.toList (offs.foldl (snapshotPush s region) words) := by
  let inv : List Nat → Array Ref → List UInt64 → VeIR.Output → VeIRCore.State → Prop :=
    fun remaining refs words b t =>
      ReadWords b t refs.toList words ∧ words.length + remaining.length ≤ layout.totalSize
  have built := linearFor (pool := pool) offs (snapshotPushEmit region) (snapshotPush s region) inv refs words
    opened declared cache (And.intro read space) (openSnapshotPush region)
    (fun off mem rest xs ws b t ext hd hc h => ?_)
  · intro rs b run ready
    obtain ⟨t, ext, hd, hc, got, _⟩ := built rs b run ready
    exact ⟨t, ext, hd, hc, got⟩
  · obtain ⟨reads, bound⟩ := h
    have flat : xs.size = ws.length := by simpa only [Array.length_toList] using reads.length
    have inRegion := inRange off mem
    have inFlags : xs.size < layout.totalSize := by simp only [flat, List.length_cons] at *; omega
    have fixed' := ext.fixed fixed
    obtain ⟨_, ar, located, _, _, initialized⟩ := fixed'.regions region r selected
    obtain ⟨ai, initLocated, _, _, initReady⟩ := fixed'.byteInit
    have data := exitCell_isSome located (initialized off inRegion)
    have flag := exitCell_isSome initLocated (initReady xs.size inFlags)
    have one := linearSnapshotByte ext.openPoint hd hc (ext.constants live names) names fixed'
      region r selected off xs.size inRegion inFlags limit _ _ data flag
    refine Linear.bind one (openSnapshotByte _ _ _) ext.openPoint (fun value c u e hd hc byte => ?_) (fun _ => openPure _)
    refine Linear.pure _ e.openPoint hd hc ⟨xs.push value, rfl, ?_, ?_⟩
    · have expected : exitByte t region off xs.size = exitByte s region off ws.length := by
        simp only [exitByte, exitCell, backingCell, ext.memory, flat]
        rfl
      unfold snapshotPush
      rw [← expected]
      simpa only [Array.toList_push, exitByte] using (e.words reads).append (ReadWords.cons byte ReadWords.nil)
    · simp only [snapshotPush, List.length_append, List.length_singleton]
      simp only [List.length_cons] at bound
      omega

private abbrev snapshotRegionEmit (region : MemRegion × Nat) (refs : Array Ref) : VeIR.Emit (ForInStep (Array Ref)) :=
  forIn (List.range region.1.size) refs (snapshotPushEmit region.2) >>= fun result => pure (.yield result)

private theorem openSnapshotRegion (region : MemRegion × Nat) (refs : Array Ref) :
    OpenEmit (snapshotRegionEmit region refs) :=
  openThen (openListLoop _ _ _ (openSnapshotPush region.2)) fun _ => openPure _

private def snapshotRegionPush (s : VeIRCore.State) (words : List UInt64) (region : MemRegion × Nat) : List UInt64 :=
  (List.range region.1.size).foldl (snapshotPush s region.2) words

private def snapshotWords (layout : MemoryLayout) (s : VeIRCore.State) : List UInt64 :=
  layout.regions.zipIdx.foldl (snapshotRegionPush s) []

private theorem zipIdx_region (layout : MemoryLayout) (item : MemRegion × Nat)
    (member : item ∈ layout.regions.zipIdx) : layout.regions[item.2]? = some item.1 := by
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp member
  rw [List.getElem?_zipIdx] at found
  cases h : layout.regions[i]? with
  | none => simp [h] at found
  | some r =>
    simp only [h, Option.map_some, Nat.zero_add] at found
    cases Option.some.inj found
    exact h

private theorem zipIdx_sizes (regions : List MemRegion) (i : Nat) :
    (regions.zipIdx i |>.map (fun r => r.1.size)).sum = (regions.map MemRegion.size).sum := by
  induction regions generalizing i with
  | nil => rfl
  | cons r tail ih => simp [ih]

private theorem linearSnapshots {pool a : VeIR.Output} {s : VeIRCore.State}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (live : ConstantsLive pool s) (names : RuntimePoolNames pool) {layout : MemoryLayout}
    {slots firstLocalSlot capacity : Nat} (fixed : RuntimeFixed pool layout slots firstLocalSlot capacity s)
    (limit : layout.totalSize < 2^63) :
    Linear pool a s (forIn layout.regions.zipIdx (#[] : Array Ref) snapshotRegionEmit) fun output b t =>
      ReadWords b t output.toList (snapshotWords layout s) := by
  let inv : List (MemRegion × Nat) → Array Ref → List UInt64 → VeIR.Output → VeIRCore.State → Prop :=
    fun remaining refs words b t => ReadWords b t refs.toList words ∧
      words.length + (remaining.map (fun r => r.1.size)).sum ≤ layout.totalSize
  have initial : inv layout.regions.zipIdx #[] [] a s := by
    refine ⟨.nil, ?_⟩
    simp [MemoryLayout.totalSize, zipIdx_sizes, regionSizes_fold]
  have built := linearFor (pool := pool) layout.regions.zipIdx snapshotRegionEmit (snapshotRegionPush s) inv #[] []
    opened declared cache initial openSnapshotRegion (fun item mem rest refs words b t ext hd hc h => ?_)
  · intro rs b run ready
    obtain ⟨t, ext, hd, hc, got, _⟩ := built rs b run ready
    exact ⟨t, ext, hd, hc, got⟩
  · obtain ⟨read, space⟩ := h
    have room : words.length + (List.range item.1.size).length ≤ layout.totalSize := by
      simp only [List.length_range]
      simp only [List.map_cons, List.sum_cons] at space
      omega
    have region := linearSnapshotRegion ext.openPoint hd hc (ext.constants live names) names (ext.fixed fixed)
      item.2 item.1 (zipIdx_region layout item mem) limit (List.range item.1.size)
        (fun off ho => List.mem_range.mp ho) refs words read room
    refine Linear.bind region (openListLoop _ _ _ (openSnapshotPush _)) ext.openPoint
      (fun next c u after declared cache read' => ?_) (fun _ => openPure _)
    have same : snapshotPush t item.2 = snapshotPush s item.2 := by
      funext ws off
      simp only [snapshotPush, exitByte, exitCell, backingCell, ext.memory]
      rfl
    refine Linear.pure _ after.openPoint declared cache ⟨next, rfl, ?_, ?_⟩
    · simpa only [snapshotRegionPush, same] using read'
    · simp only [snapshotRegionPush, snapshotPushLength, List.length_range]
      simp only [List.map_cons, List.sum_cons] at space
      omega

private def exitWords (layout : MemoryLayout) (callCount capacity : Nat) (st : VeIRCore.State) : List UInt64 :=
  [exitCell st .arena VeIR.trapSlot] ++
    (List.range callCount).map (fun i => exitCell st .arena (VeIR.firstReturnSlot + i)) ++
    snapshotWords layout st ++ [exitCell st .arena VeIR.traceCountSlot] ++
    (List.range (capacity * 3)).map (exitCell st .trace)

private theorem linearResultWire {pool a : VeIR.Output} {s : VeIRCore.State}
    (opened : OpenPoint a) (declared : ConstantsDeclared a) (cache : CacheReads a s)
    (live : ConstantsLive pool s) (names : RuntimePoolNames pool) {layout : MemoryLayout}
    {slots capacity : Nat} (fixed : RuntimeFixed pool layout slots a.firstLocalSlot capacity s)
    (callCount : Nat) (boundary : VeIR.firstReturnSlot + callCount ≤ a.firstLocalSlot)
    (enough : a.firstLocalSlot ≤ slots) (limit : layout.totalSize < 2^63)
    (capacityLimit : capacity * 3 < 2^63) :
    Linear pool a s (VeIR.resultWire layout callCount capacity) fun refs b t =>
      ReadWords b t refs (exitWords layout callCount capacity s) := by
  let retSlots := List.range callCount
  let traceSlots := List.range (capacity * 3)
  let traceLoad := fun i => (do VeIR.load (← VeIR.gep (VeIR.ptrRef "%trace") .i64 i) : VeIR.Emit Ref)
  have resultForm : VeIR.resultWire layout callCount capacity =
      (VeIR.readLocal VeIR.trapSlot >>= fun trap =>
      retSlots.mapM (fun i => VeIR.readLocal (VeIR.firstReturnSlot + i)) >>= fun returns =>
      forIn layout.regions.zipIdx #[] snapshotRegionEmit >>= fun bytes =>
      VeIR.readLocal VeIR.traceCountSlot >>= fun count =>
      traceSlots.mapM traceLoad >>= fun trace =>
      pure ([trap] ++ returns ++ bytes.toList ++ [count] ++ trace)) := by
    unfold VeIR.resultWire retSlots traceSlots traceLoad
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range']
    delta snapshotRegionEmit snapshotPushEmit snapshotByteEmit
    simp only [bind_assoc]
  rw [resultForm]
  have readSlot (slot : Nat) (inside : slot < a.firstLocalSlot) {b : VeIR.Output} {t : VeIRCore.State}
      (ext : LinearExtension a b s t) (declared : ConstantsDeclared b) (cache : CacheReads b t) :
      Linear pool b t (VeIR.readLocal slot) (fun r c u => WordRead c u r w64 (exitCell s .arena slot)) := by
    have bound := Nat.lt_of_lt_of_le inside enough
    have target := ext.fixed fixed
    obtain ⟨ar, backed, _, _, ready⟩ := target.arena
    have cell := exitCell_isSome backed (ready slot bound).2
    exact linearReadLocal ext.openPoint declared cache target slot (ext.localBoundary ▸ inside) bound _
      (by simpa only [exitCell, backingCell, ext.memory] using cell)
  have trapBound : VeIR.trapSlot < a.firstLocalSlot := by
    have h : VeIR.trapSlot < VeIR.firstReturnSlot := by decide
    omega
  have countBound : VeIR.traceCountSlot < a.firstLocalSlot := by
    have h : VeIR.traceCountSlot < VeIR.firstReturnSlot := by decide
    omega
  refine Linear.bind (readSlot _ trapBound (.refl _ _ opened) declared cache) (openReadLocal _) opened
    (fun trap b t ext hd hc flag => ?_) (fun _ => ?_)
  · have returns := linearMapWords (pool := pool) retSlots (fun i => VeIR.readLocal (VeIR.firstReturnSlot + i))
      (fun i => exitCell s .arena (VeIR.firstReturnSlot + i)) ext.openPoint hd hc (fun i => openReadLocal (VeIR.firstReturnSlot + i))
      (fun i mem c u e hd hc => readSlot _ (by have : i < callCount := List.mem_range.mp mem; omega)
        (ext.trans e) hd hc)
    refine Linear.bind returns (openListMapM _ _ (fun _ => openReadLocal _)) ext.openPoint
      (fun returns c u er hd hc retRead => ?_) (fun _ => ?_)
    · have together := ext.trans er
      have bytes := linearSnapshots er.openPoint hd hc (together.constants live names) names (together.fixed fixed) limit
      refine Linear.bind bytes (openListLoop _ _ _ openSnapshotRegion) er.openPoint
        (fun bytes d v eb hd hc byteRead => ?_) (fun _ => ?_)
      · refine Linear.bind (readSlot _ countBound (together.trans eb) hd hc) (openReadLocal _) eb.openPoint
          (fun count e x ec hd hc countRead => ?_) (fun _ => ?_)
        · have beforeTrace := together.trans (eb.trans ec)
          have trace := linearMapWords (pool := pool) traceSlots traceLoad (exitCell s .trace) ec.openPoint hd hc
            (fun _ => openLoadAt _ _ _) (fun i mem f y et hd hc => ?_)
          · refine Linear.bind trace (openListMapM _ _ (fun _ => openLoadAt _ _ _)) ec.openPoint
              (fun trace _ _ et hd hc traceRead => ?_) (fun _ => openPure _)
            have last := (eb.trans ec).trans et
            have head := ReadWords.cons ((er.trans last).word flag) ReadWords.nil
            have observed : snapshotWords layout u = snapshotWords layout s := by
              have pushes : snapshotRegionPush u = snapshotRegionPush s := by
                funext ws item
                have eq : snapshotPush u item.2 = snapshotPush s item.2 := by
                  funext q off
                  simp only [snapshotPush, exitByte, exitCell, backingCell, together.memory]
                  rfl
                simp only [snapshotRegionPush, eq]
              simp only [snapshotWords, pushes]
            have finalBytes := (ec.trans et).words byteRead
            rw [observed] at finalBytes
            exact Linear.pure _ et.openPoint hd hc
              ((((head.append (last.words retRead)).append finalBytes).append
                (ReadWords.cons (et.word countRead) ReadWords.nil)).append traceRead)
          · have ctx := beforeTrace.trans et
            have runtime := ctx.fixed fixed
            obtain ⟨ar, backed, kind, size, ready⟩ := runtime.trace
            have inside : i < capacity * 3 := List.mem_range.mp mem
            have ptr : PointerRead f y (VeIR.ptrRef "%trace") ⟨.trace, 0⟩ :=
              ⟨otherPrefix 't' "race" (by decide) _, runtime_pointer y _ _ runtime.tracePtr⟩
            have word := exitCell_isSome backed (ready i inside)
            exact linearLoadAt et.openPoint hd hc (ctx.constants live names) names .i64 _ .trace i ar _ ptr
              backed kind (by omega) (by rw [size]; omega) (by simpa only [exitCell, backingCell, ctx.memory] using word)
        · exact openThen (openListMapM _ _ (fun _ => openLoadAt _ _ _)) fun _ => openPure _
      · exact openThen (openReadLocal _) fun _ => openThen (openListMapM _ _ (fun _ => openLoadAt _ _ _)) fun _ => openPure _
    · exact openThen (openListLoop _ _ _ openSnapshotRegion) fun _ => openThen (openReadLocal _) fun _ =>
        openThen (openListMapM _ _ (fun _ => openLoadAt _ _ _)) fun _ => openPure _
  · exact openThen (openListMapM _ _ (fun _ => openReadLocal _)) fun _ =>
      openThen (openListLoop _ _ _ openSnapshotRegion) fun _ => openThen (openReadLocal _) fun _ =>
      openThen (openListMapM _ _ (fun _ => openLoadAt _ _ _)) fun _ => openPure _

private theorem snapshotByte_matches {layout : MemoryLayout} {st : VeIRCore.State} {mem : Memory}
    (matched : MemoryMatches layout mem st) (i : Nat) (r : MemRegion) (selected : layout.regions[i]? = some r)
    (off : Nat) (bound : off < r.size) (start : Nat)
    (flat : start = (layout.regions.take i).foldl (fun size region => size + region.size) 0) :
    exitByte st i off (start + off) = snapshotWord mem[r.base + off.toUInt64]? := by
  subst start
  obtain ⟨init, byte⟩ := matched i r selected off bound
  unfold exitByte exitCell
  cases found : mem[r.base + off.toUInt64]? with
  | none => simp [found] at init; simp [init, snapshotWord]
  | some b =>
    simp [found] at init
    simp [init, byte b found, snapshotWord]

private theorem snapshotRange_matches {layout : MemoryLayout} {st : VeIRCore.State} {mem : Memory}
    (matched : MemoryMatches layout mem st) (i : Nat) (r : MemRegion) (selected : layout.regions[i]? = some r)
    (start : Nat) (flat : start = (layout.regions.take i).foldl (fun size region => size + region.size) 0)
    (off count : Nat) (fits : off + count ≤ r.size) (leading : List UInt64) (length : leading.length = start + off) :
    (List.range' off count).foldl (snapshotPush st i) leading =
      leading ++ (List.range' off count).map (fun k => snapshotWord mem[r.base + k.toUInt64]?) := by
  induction count generalizing off leading with
  | zero => simp
  | succ count ih =>
    rw [List.range'_succ, List.foldl_cons, List.map_cons]
    have current := snapshotByte_matches matched i r selected off (by omega) start flat
    have update : snapshotPush st i leading off = leading ++ [snapshotWord mem[r.base + off.toUInt64]?] := by
      simp only [snapshotPush, length, current]
    rw [update, ih (off + 1) (by omega) _ (by simp [length, Nat.add_assoc])]
    simp [List.append_assoc]

private theorem snapshotRegions_match {layout : MemoryLayout} {st : VeIRCore.State} {mem : Memory}
    (agrees : MemoryMatches layout mem st) (before after : List MemRegion)
    (split : layout.regions = before ++ after) (words : List UInt64)
    (length : words.length = (before.map MemRegion.size).sum) :
    (after.zipIdx before.length).foldl (snapshotRegionPush st) words =
      words ++ (expectedSnapshot ⟨after⟩ mem).map snapshotWord := by
  induction after generalizing before words with
  | nil => simp [expectedSnapshot]
  | cons r tail ih =>
    have placed : layout.regions[before.length]? = some r := by
      rw [split, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have beforeSize : words.length = (layout.regions.take before.length).foldl
        (fun size region => size + region.size) 0 := by
      rw [split, List.take_append_length, regionSizes_fold, Nat.zero_add]
      exact length
    have add := snapshotRange_matches agrees before.length r placed words.length beforeSize
      0 r.size (by omega) words (by omega)
    rw [← List.range_eq_range'] at add
    let extra := (List.range r.size).map (fun k => snapshotWord mem[r.base + k.toUInt64]?)
    have afterOne : snapshotRegionPush st words (r, before.length) = words ++ extra := add
    have split' : layout.regions = (before ++ [r]) ++ tail := by simp [split, List.append_assoc]
    have length' : (words ++ extra).length = ((before ++ [r]).map MemRegion.size).sum := by
      simp [extra, length, List.sum_append]
    have go := ih (before ++ [r]) split' (words ++ extra) length'
    simp only [List.length_append, List.length_singleton] at go
    rw [List.zipIdx_cons, List.foldl_cons, afterOne, go]
    simp only [expectedSnapshot, List.flatMap_cons, List.map_append, List.map_map, List.append_assoc, extra]
    rfl

private theorem snapshotWords_match {layout : MemoryLayout} {st : VeIRCore.State} {mem : Memory}
    (agrees : MemoryMatches layout mem st) :
    snapshotWords layout st = (expectedSnapshot layout mem).map snapshotWord := by
  cases layout with
  | mk regions =>
    simpa only [snapshotWords, List.length_nil, List.nil_append] using snapshotRegions_match agrees [] regions rfl [] rfl

private theorem foldExec_steps (blocks : Blocks) (returns : Nat) (block : VeIRCore.Block)
    (code : List Instruction) (offset : Nat) (s t : VeIRCore.State)
    (placed : ∀ i instr, code[i]? = some instr → block.body[offset + i]? = some instr)
    (ran : code.foldlM execInstruction s = .ok t) :
    Steps blocks returns ⟨block, offset, s⟩ code.length ⟨block, offset + code.length, t⟩ := by
  induction code generalizing offset s with
  | nil => cases Except.ok.inj ran; exact .refl _
  | cons instr tail ih =>
    change (execInstruction s instr >>= fun mid => tail.foldlM execInstruction mid) = .ok t at ran
    obtain ⟨mid, executed, rest⟩ := veir_except_bind_ok ran
    have lookup : block.body[offset]? = some instr := placed 0 _ rfl
    have subsequent (i : Nat) (cmd : Instruction) (found : tail[i]? = some cmd) :
        block.body[offset + 1 + i]? = some cmd := by
      rw [Nat.add_assoc, Nat.add_comm 1]; exact placed (i + 1) cmd found
    have done := Steps.next (step_instruction lookup executed) (ih (offset + 1) mid subsequent rest)
    rw [Nat.add_assoc, Nat.add_comm 1] at done
    exact done

/-- The `finish` block emitted by `begin`, `resultWire` and its return
    terminator. The pool includes constants declared later by the header. -/
structure RuntimeFinishCode (layout : MemoryLayout) (callCount capacity firstLocalSlot : Nat)
    (pool : VeIR.Output) (finish : VeIRCore.Block) (arity : Nat) : Prop where
  poolNames : RuntimePoolNames pool
  emitted : ∃ (before after : VeIR.Output) (refs : List Ref),
    ConstantsDeclared before ∧ before.firstLocalSlot = firstLocalSlot ∧ before.localValues = {} ∧
    before.blocks[before.point]? = some ⟨"finish", [], #[], none⟩ ∧
    (VeIR.resultWire layout callCount capacity).run before = .ok (refs, after) ∧
    after.constantDecls.toList <+: pool.constantDecls.toList ∧
    after.blocks[before.point]?.map (fun b => (⟨b.label, b.args, b.body, .ret refs⟩ : VeIRCore.Block)) =
      some finish ∧ refs.length = arity

private theorem resultWireSteps (layout : MemoryLayout) (callCount capacity slots firstLocalSlot : Nat)
    (pool : VeIR.Output) (blocks : Blocks) (finish : VeIRCore.Block) (arity : Nat) (st : VeIRCore.State)
    (code : RuntimeFinishCode layout callCount capacity firstLocalSlot pool finish arity)
    (live : ConstantsLive pool st) (fixed : RuntimeFixed pool layout slots firstLocalSlot capacity st)
    (reserved : VeIR.firstReturnSlot + callCount ≤ firstLocalSlot) (allocated : firstLocalSlot ≤ slots)
    (layoutBound : layout.totalSize < 2^63) (traceBound : capacity * 3 < 2^63) :
    ∃ next, Steps blocks arity ⟨finish, 0, st⟩ finish.body.size ⟨finish, finish.body.size, next⟩ ∧
      step blocks arity ⟨finish, finish.body.size, next⟩ = .ok (.done (exitWords layout callCount capacity st)) := by
  obtain ⟨before, after, refs, declared, boundary, emptyCache, openBlock, built, poolExt, assembled, count⟩ := code.emitted
  have opened : OpenPoint before := ⟨_, openBlock, rfl⟩
  have cache : CacheReads before st := by
    intro slot r h
    simp [emptyCache] at h
  have simulation := linearResultWire opened declared cache live code.poolNames (boundary.symm ▸ fixed) callCount
    (boundary.symm ▸ reserved) (boundary.symm ▸ allocated) layoutBound traceBound
  obtain ⟨next, extendsBlock, _, _, values⟩ := simulation refs after built poolExt
  obtain ⟨draft, body, placed, _, _, builtBlock, exec⟩ := extendsBlock.appended
  rw [openBlock] at placed
  cases Option.some.inj placed
  rw [builtBlock, Option.map_some] at assembled
  cases Option.some.inj assembled
  simp only [Array.empty_append]
  have loc : ∀ i instr, body.toList[i]? = some instr → body[0+i]? = some instr := by simp
  have ranBody := foldExec_steps blocks arity ⟨"finish", [], body, .ret refs⟩ body.toList 0 st next loc exec
  refine ⟨next, by simpa only [Array.length_toList, Nat.zero_add] using ranBody, ?_⟩
  have read := values.mapM
  have ended : body[body.size]? = none := Array.getElem?_eq_none (Nat.le_refl _)
  simp only [step, ended, count, beq_self_eq_true, ite_true, read, bind, Except.bind, pure, Except.pure]

private theorem exitReturns (st : VeIRCore.State) (returns : Array UInt64) (callCount : Nat)
    (size : returns.size = callCount)
    (cells : ∀ i < callCount, backingCell st .arena (VeIR.firstReturnSlot + i) = returns[i]?) :
    (List.range callCount).map (fun i => exitCell st .arena (VeIR.firstReturnSlot + i)) = returns.toList := by
  apply List.ext_getElem?
  intro i
  have right : returns.toList[i]? = returns[i]? := Array.getElem?_toList
  rw [List.getElem?_map, right]
  by_cases inside : i < callCount
  · rw [List.getElem?_range inside, Option.map_some, exitCell, cells i inside]
    rw [Array.getElem?_eq_getElem (show i < returns.size by omega)]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by omega)]
    rfl

private theorem exitTrace {pool : VeIR.Output} {layout : MemoryLayout} {slots firstLocalSlot capacity : Nat}
    {st : VeIRCore.State} (fixed : RuntimeFixed pool layout slots firstLocalSlot capacity st) :
    ∀ i < ((List.range (capacity * 3)).map (exitCell st .trace)).length,
      backingCell st .trace i = ((List.range (capacity * 3)).map (exitCell st .trace))[i]? := by
  intro i inside
  have valid : i < capacity * 3 := by simpa using inside
  obtain ⟨ar, present, _, _, ready⟩ := fixed.trace
  rw [List.getElem?_map, List.getElem?_range valid, Option.map_some]
  exact exitCell_isSome present (ready _ valid)

/-- From the emitted, assembled `finish` block, execute every return value,
    snapshot byte and trace word through the actual return terminator. -/
theorem veir_finish_steps_of_code (layout : MemoryLayout) (calls : List Invocation) (capacity slots firstLocalSlot : Nat)
    (pool : VeIR.Output) (blocks : Blocks) (finish : VeIRCore.Block) (arity : Nat) (st : VeIRCore.State)
    (mem : Memory) (returns : Array UInt64) (trace : Array RuntimeEvent) (source : Array MemEvent)
    (code : RuntimeFinishCode layout calls.length capacity firstLocalSlot pool finish arity)
    (live : ConstantsLive pool st) (fixed : RuntimeFixed pool layout slots firstLocalSlot capacity st)
    (reserved : VeIR.firstReturnSlot + calls.length ≤ firstLocalSlot) (allocated : firstLocalSlot ≤ slots)
    (layoutBound : layout.totalSize < 2^63) (traceBound : capacity * 3 < 2^63)
    (flag : backingCell st .arena VeIR.trapSlot = some 0) (returnSize : returns.size = calls.length)
    (returnSlots : ∀ i < calls.length, backingCell st .arena (VeIR.firstReturnSlot + i) = returns[i]?)
    (memory : MemoryMatches layout mem st) (recorded : TraceMatches capacity trace st)
    (tags : TraceTags calls trace source) :
    ∃ next wire, Steps blocks arity ⟨finish, 0, st⟩ finish.body.size ⟨finish, finish.body.size, next⟩ ∧
      step blocks arity ⟨finish, finish.body.size, next⟩ = .ok (.done wire) ∧
      WireMatches layout calls capacity wire false returns (expectedSnapshot layout mem) source ∧
      decodeWire layout calls capacity wire = .ok (false, returns, expectedSnapshot layout mem, source) := by
  obtain ⟨next, run, ended⟩ := resultWireSteps layout calls.length capacity slots firstLocalSlot
    pool blocks finish arity st code live fixed reserved allocated layoutBound traceBound
  have words : exitWords layout calls.length capacity st =
      runtimeWire 0 returns layout mem trace.size ((List.range (capacity * 3)).map (exitCell st .trace)) := by
    have zero : exitCell st .arena VeIR.trapSlot = 0 := by simp [exitCell, flag]
    have count : exitCell st .arena VeIR.traceCountSlot = trace.size.toUInt64 := by simp [exitCell, recorded.2.1]
    rw [exitWords, zero, count, exitReturns _ _ _ returnSize returnSlots, snapshotWords_match memory]
    rfl
  rw [words] at ended
  have wire := veir_runtime_wire_matches layout calls capacity mem st returns trace source
    ((List.range (capacity * 3)).map (exitCell st .trace)) false returnSize (by omega)
    (by simp [Nat.mul_comm]) (exitTrace fixed) recorded tags
  exact ⟨next, _, run, ended, wire, veir_decodeWire_of_matches _ _ _ _ _ _ _ _ wire⟩

/-- The application trap flag reaches the actual return wire. All backing
    cells that `finish` reads are defined by `RuntimeFixed`; the source
    memory and trace need no agreement hypotheses on this path. -/
theorem veir_trap_steps_of_code (layout : MemoryLayout) (callCount capacity slots firstLocalSlot : Nat)
    (pool : VeIR.Output) (blocks : Blocks) (finish : VeIRCore.Block) (arity : Nat) (st : VeIRCore.State)
    (one : Ref) (code : RuntimeFinishCode layout callCount capacity firstLocalSlot pool finish arity)
    (live : ConstantsLive pool st) (fixed : RuntimeFixed pool layout slots firstLocalSlot capacity st)
    (declared : ConstantsDeclared pool) (cached : pool.constants[(64, (1 : UInt64))]? = some one)
    (reserved : VeIR.firstReturnSlot + callCount ≤ firstLocalSlot) (allocated : firstLocalSlot ≤ slots)
    (layoutBound : layout.totalSize < 2^63) (traceBound : capacity * 3 < 2^63)
    (found : blocks["finish"]? = some finish) (noArgs : finish.args = []) :
    let trap : VeIRCore.Block := ⟨"trap", [], #[.store .i64 one (VeIR.ptrRef s!"%slot{VeIR.trapSlot}")],
      .br ⟨"finish", []⟩⟩
    ∃ next wire, Steps blocks arity ⟨trap, 0, st⟩ (2 + finish.body.size) ⟨finish, finish.body.size, next⟩ ∧
      step blocks arity ⟨finish, finish.body.size, next⟩ = .ok (.done wire) ∧ wire[0]? = some 1 := by
  have flagBound : VeIR.trapSlot < slots := by
    have h : VeIR.trapSlot < VeIR.firstReturnSlot := by decide
    omega
  obtain ⟨trapped, transition, newLive, newFixed, flag, _⟩ := veir_trap_to_finish_steps pool layout slots firstLocalSlot
    capacity blocks arity st one finish live fixed flagBound declared cached found noArgs
  obtain ⟨next, run, ended⟩ := resultWireSteps layout callCount capacity slots firstLocalSlot
    pool blocks finish arity trapped code newLive newFixed reserved allocated layoutBound traceBound
  refine ⟨next, _, transition.trans run, ended, ?_⟩
  simp [exitWords, exitCell, flag]

/-- Hoisted constants named by `VeIR.constant` use the `%k` namespace,
    disjoint from temporaries written by the finish block. -/
theorem veir_runtime_pool_names (setup : VeIR.Output)
    (hoisted : ∀ name w word, Instruction.bind name (.const w word) ∈ setup.constantDecls.toList →
      ∃ tail : String, name = "%k" ++ tail) : RuntimePoolNames setup := by
  intro name w word decl i
  obtain ⟨tail, rfl⟩ := hoisted _ _ _ decl
  exact otherPrefix 'k' tail (by decide) 0 i (Nat.zero_le _)

/-- Recover the finish execution certificate from the emitted block at its
    original position, once the module's actual block map has been built. -/
theorem veir_finish_code_of_assembly (layout : MemoryLayout) (callCount capacity : Nat)
    (setup before after body : VeIR.Output) (refs : List Ref) (m : VeIRModule) (blocks : Blocks)
    (names : RuntimePoolNames setup) (declared : ConstantsDeclared before)
    (emptyCache : before.localValues = {}) (entryPresent : 0 < setup.blocks.size)
    (began : before.blocks[before.point]? = some ⟨"finish", [], #[], none⟩)
    (built : (VeIR.resultWire layout callCount capacity).run before = .ok (refs, after))
    (samePoint : after.point = before.point)
    (poolExt : after.constantDecls.toList <+: setup.constantDecls.toList)
    (terminated : (VeIR.terminate (.ret refs)).run after = .ok ((), body))
    (finished : VeIR.finishModule setup body refs.length = .ok m)
    (mapped : buildBlockMap m.blocks = .ok blocks) :
    ∃ finish, blocks["finish"]? = some finish ∧ finish.args = [] ∧
      RuntimeFinishCode layout callCount capacity before.firstLocalSlot setup finish refs.length := by
  have opened : OpenPoint before := ⟨_, began, rfl⟩
  obtain ⟨ext, _⟩ := veir_resultWire_mono layout callCount capacity before refs after opened built
  obtain ⟨draft, hd, shape⟩ := ext.blocks before.point _ began
  have closed : body.blocks[before.point]? = some {draft with term := some (.ret refs)} := by
    cases Except.ok.inj terminated
    change (after.blocks.modify after.point _)[before.point]? = _
    simp [samePoint, Array.getElem?_modify, hd]
  obtain ⟨finish, hblock, hargs, _, correct⟩ := veir_finish_body_prefix body setup body m refs.length
    before.point {draft with term := some (.ret refs)} blocks entryPresent (.refl _) closed finished mapped
  have right : finish = ⟨draft.label, draft.args, draft.body, .ret refs⟩ := correct _ rfl
  have label : draft.label = "finish" := shape.label
  have args : draft.args = [] := shape.args
  refine ⟨finish, by simpa only [label] using hblock, hargs.trans args, names, before, after, refs,
    declared, rfl, emptyCache, began, built, poolExt, ?_, rfl⟩
  rw [hd, Option.map_some, right]

/-- State after the entry block initializes the arena, regions and byte
    flags. The trace allocation exists, and its cells are initialized by
    the `clear` loop. -/
structure RuntimeEntryState (layout : MemoryLayout) (slots firstLocalSlot capacity : Nat)
    (st : VeIRCore.State) : Prop where
  arenaPtr : st.values["%arena"]? = some (.ptr ⟨.arena, 0⟩)
  arena : ∃ a : Allocation, st.memory[Buffer.arena]? = some a ∧ a.elem = .i64 ∧ a.size = slots ∧
    ∀ i < slots, st.values[s!"%slot{i}"]? = some (.ptr ⟨.arena, (i : Int)⟩) ∧ a.cells[i]? = some 0
  localInitPtr : st.values["%local_init"]? = some (.ptr ⟨.localInit, 0⟩)
  localInit : ∃ a : Allocation, st.memory[Buffer.localInit]? = some a ∧ a.elem = .i8 ∧ a.size = slots
  localInitSlots : ∀ i, firstLocalSlot ≤ i → i < slots →
    st.values[s!"%slot_init{i}"]? = some (.ptr ⟨.localInit, (i : Int)⟩)
  tracePtr : st.values["%trace"]? = some (.ptr ⟨.trace, 0⟩)
  trace : ∃ a : Allocation, st.memory[Buffer.trace]? = some a ∧ a.elem = .i64 ∧
    a.size = max 1 (capacity * 3)
  byteInitPtr : st.values["%byte_init"]? = some (.ptr ⟨.byteInit, 0⟩)
  byteInit : ∃ a : Allocation, st.memory[Buffer.byteInit]? = some a ∧ a.elem = .i8 ∧
    a.size = max 1 layout.totalSize ∧ ∀ k < layout.totalSize, a.cells[k]? = some 0
  regions : ∀ (i : Nat) (r : MemRegion), layout.regions[i]? = some r →
    st.values[s!"%r{i}"]? = some (.ptr ⟨.region i, 0⟩) ∧
    ∃ a : Allocation, st.memory[Buffer.region i]? = some a ∧ a.elem = .i8 ∧ a.size = r.size ∧
      ∀ off < r.size, a.cells[off]? = some 0

private theorem regionOffsetWithin (layout : MemoryLayout) (i : Nat) (r : MemRegion)
    (index : layout.regions[i]? = some r) (off : Nat) (inside : off < r.size) :
    (layout.regions.take i).foldl (fun size region => size + region.size) 0 + off < layout.totalSize := by
  have tail : layout.regions.drop i = r :: layout.regions.drop (i + 1) := by
    have atZero : (layout.regions.drop i)[0]? = some r := by simpa using index
    rw [← List.drop_drop]
    generalize layout.regions.drop i = xs at atZero ⊢
    cases xs with
    | nil => cases atZero
    | cons front tail =>
      cases Option.some.inj atZero
      rfl
  have total : layout.totalSize =
      (layout.regions.take i).foldl (fun size region => size + region.size) 0 + r.size +
      ((layout.regions.drop (i+1)).map MemRegion.size).sum := by
    rw [MemoryLayout.totalSize, regionSizes_fold, regionSizes_fold, Nat.zero_add, Nat.zero_add]
    have split := List.take_append_drop i layout.regions
    have mapSum := congrArg (fun rs : List MemRegion => (rs.map MemRegion.size).sum) split
    rw [List.map_append, List.sum_append, tail, List.map_cons, List.sum_cons] at mapSum
    omega
  omega

/-- From the `clear` block reached by `entry`, finish the header and establish
    the complete runtime invariant, including the empty memory and trace. -/
theorem veir_header_clear_steps (setup : VeIR.Output) (layout : MemoryLayout)
    (slots firstLocalSlot capacity : Nat) (blocks : Blocks) (arity : Nat) (code : ClearCode)
    (start : VeIRCore.Block) (st : VeIRCore.State)
    (entry : RuntimeEntryState layout slots firstLocalSlot capacity st)
    (live : ConstantsLive setup st) (guard : blocks["clear"]? = some code.guard)
    (body : blocks["clearStep"]? = some code.body) (destination : blocks[code.start]? = some start)
    (noArgs : start.args = []) (limit : capacity * 3 < 2^63)
    (room : VeIR.memoryResultSlot < slots)
    (testFresh : code.testName ≠ "%clearIndex") (ptrFresh : code.ptrName ≠ "%clearIndex")
    (stable : ∀ name ∈ [code.size.name, code.zero.name, code.one.name, "%trace"], name ∉ code.writes)
    (constantStable : ∀ name w v, Instruction.bind name (.const w v) ∈ setup.constantDecls.toList →
      name ∉ code.writes)
    (pointerStable : ∀ name p, st.values[name]? = some (.ptr p) → name ∉ code.writes)
    (index : st.integer w64 (VeIR.intRef "%clearIndex") = .ok 0)
    (readsSize : st.integer w64 code.size = .ok (capacity * 3).toUInt64)
    (readsZero : st.integer w64 code.zero = .ok 0) (readsOne : st.integer w64 code.one = .ok 1) :
    ∃ fuel next, Steps blocks arity ⟨code.guard, 0, st⟩ fuel ⟨start, 0, next⟩ ∧
      ConstantsLive setup next ∧ RuntimeFixed setup layout slots firstLocalSlot capacity next ∧
      MemoryMatches layout {} next ∧ TraceMatches capacity #[] next ∧
      backingCell next .arena VeIR.trapSlot = some 0 ∧ ∀ i < slots, backingCell next .arena i = some 0 := by
  obtain ⟨atTrace, ptrTrace, tyTrace, sizeTrace⟩ := entry.trace
  obtain ⟨fuel, next, cleared, run, finalTrace, finalType, finalSize, finalZeros, keepMem, keepValues⟩ :=
    veir_clear_loop_steps blocks arity code start (capacity * 3) 0 st atTrace guard body destination noArgs
      testFresh ptrFresh stable limit (Nat.zero_le _) entry.tracePtr ptrTrace tyTrace sizeTrace
      (fun i h => (Nat.not_lt_zero i h).elim) index readsSize readsZero readsOne
  have pr (name : String) (p : Pointer) (found : st.values[name]? = some (.ptr p)) :
      next.values[name]? = some (.ptr p) := (keepValues name (pointerStable name p found)).trans found
  have savedConstants : ConstantsLive setup next := by
    intro name w v decl
    have saved := keepValues name (constantStable name w v decl)
    simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, saved] using live name w v decl
  obtain ⟨arena, atArena, arenaType, arenaSize, arenaCells⟩ := entry.arena
  have finalArena := (keepMem Buffer.arena (by decide)).trans atArena
  have arenaZero (i : Nat) (inside : i < slots) : backingCell next .arena i = some 0 := by
    simp [backingCell, finalArena, (arenaCells i inside).2]
  obtain ⟨flags, atFlags, flagType, flagSize, flagCells⟩ := entry.byteInit
  have finalFlags := (keepMem Buffer.byteInit (by decide)).trans atFlags
  have fixed : RuntimeFixed setup layout slots firstLocalSlot capacity next := by
    refine ⟨pr _ _ entry.arenaPtr, ⟨arena, finalArena, arenaType, arenaSize, fun i hi => ?_⟩,
      pr _ _ entry.localInitPtr, ?_, fun i first hi => pr _ _ (entry.localInitSlots i first hi),
      pr _ _ entry.tracePtr, ⟨cleared, finalTrace, finalType, finalSize, fun k hk => ?_⟩,
      pr _ _ entry.byteInitPtr, ⟨flags, finalFlags, flagType, flagSize, fun k hk => ?_⟩, ?_⟩
    · obtain ⟨ptr, zero⟩ := arenaCells i hi
      exact ⟨pr _ _ ptr, by simp [zero]⟩
    · rw [keepMem Buffer.localInit (by decide)]; exact entry.localInit
    · simp only [finalZeros k hk, Option.isSome_some]
    · simp only [flagCells k hk, Option.isSome_some]
    · intro i r lookup
      obtain ⟨ptr, alloc, atReg, elem, size, cells⟩ := entry.regions i r lookup
      exact ⟨pr _ _ ptr, alloc, (keepMem (.region i) (by simp)).trans atReg,
        elem, size, fun offset valid => by simp only [cells offset valid, Option.isSome_some]⟩
  have mem : MemoryMatches layout {} next := by
    apply veir_memory_matches_empty
    intro i r found off within
    have bound := regionOffsetWithin layout i r found off within
    simp [backingCell, finalFlags, flagCells _ bound]
  have trapBound : VeIR.trapSlot < slots := by
    exact Nat.lt_trans (by decide : VeIR.trapSlot < VeIR.memoryResultSlot) room
  have countBound : VeIR.traceCountSlot < slots := by
    exact Nat.lt_trans (by decide : VeIR.traceCountSlot < VeIR.memoryResultSlot) room
  exact ⟨fuel, next, run, savedConstants, fixed, mem, veir_trace_matches_empty capacity next (arenaZero _ countBound),
    arenaZero _ trapBound, arenaZero⟩

/-- The consecutive stores at the end of the entry block initialize every
    arena backing word, including locals whose separate flags are false. -/
theorem veir_header_arena_zero_steps (blocks : Blocks) (arity : Nat) (block : VeIRCore.Block)
    (st : VeIRCore.State) (arena : Allocation) (base slots i : Nat) (zero : Ref)
    (arenaAt : st.memory[Buffer.arena]? = some arena) (elem : arena.elem = .i64) (size : arena.size = slots)
    (within : i ≤ slots) (previous : ∀ j < i, arena.cells[j]? = some 0)
    (word : st.integer w64 zero = .ok 0)
    (ptrs : ∀ j < slots, st.values[s!"%slot{j}"]? = some (.ptr ⟨.arena, (j : Int)⟩))
    (instructions : ∀ j < slots, block.body[base + j]? = some (.store .i64 zero (VeIR.ptrRef s!"%slot{j}"))) :
    ∃ next cleared, Steps blocks arity ⟨block, base + i, st⟩ (slots - i) ⟨block, base + slots, next⟩ ∧
      next.memory[Buffer.arena]? = some cleared ∧ cleared.elem = .i64 ∧ cleared.size = slots ∧
      (∀ j < slots, cleared.cells[j]? = some 0) ∧ next.values = st.values ∧
      ∀ b : Buffer, b ≠ .arena → next.memory[b]? = st.memory[b]? := by
  by_cases more : i < slots
  · let marked : Allocation := {arena with cells := arena.cells.insert i 0}
    let advanced : VeIRCore.State := {st with memory := st.memory.insert .arena marked}
    have ptr := runtime_pointer st _ _ (ptrs i more)
    have fits : checkedAccess st ⟨.arena, (i : Int)⟩ .i64 = .ok arena := by
      simp [checkedAccess, allocation, arenaAt, elem, size, more, bind, Except.bind, pure, Except.pure]
    have zeroed : execInstruction st (.store .i64 zero (VeIR.ptrRef s!"%slot{i}")) = .ok advanced := by
      rw [execInstruction]
      change (do
        let v ← st.integer w64 zero
        let p ← st.pointer (VeIR.ptrRef s!"%slot{i}")
        let alloc ← checkedAccess st p .i64
        pure {st with memory := st.memory.insert p.buffer {alloc with cells := alloc.cells.insert p.offset.toNat v}}) = _
      simp only [word, ptr, bind, Except.bind, fits]
      rfl
    have here := step_instruction (blocks := blocks) (returns := arity) (instructions i more) zeroed
    have arenaNow : advanced.memory[Buffer.arena]? = some marked := by simp [advanced]
    have markedZero (j : Nat) (hj : j < i + 1) : marked.cells[j]? = some 0 := by
      by_cases eq : i = j
      · subst j; simp [marked]
      · simpa [marked, Std.HashMap.getElem?_insert, eq] using previous j (by omega)
    have wordNow : advanced.integer w64 zero = .ok 0 := word
    have ptrsNow : ∀ j < slots, advanced.values[s!"%slot{j}"]? = some (.ptr ⟨.arena, (j : Int)⟩) := ptrs
    obtain ⟨next, cleared, steps, place, ty, len, cells, vals, keep⟩ :=
      veir_header_arena_zero_steps blocks arity block advanced marked base slots (i+1) zero arenaNow elem size
        (by omega) markedZero wordNow ptrsNow instructions
    rw [← Nat.add_assoc] at steps
    have joined := Steps.next here steps
    rw [show slots - (i+1) + 1 = slots - i by omega] at joined
    refine ⟨next, cleared, joined, place, ty, len, cells, vals, ?_⟩
    intro b other
    rw [keep b other]
    simp [advanced, Std.HashMap.getElem?_insert, Ne.symm other]
  · have eq : i = slots := by omega
    subst i
    exact ⟨st, arena, by simpa using (Steps.refl (blocks := blocks) (returns := arity) ⟨block, base + slots, st⟩),
      arenaAt, elem, size, previous, rfl, fun _ _ => rfl⟩
termination_by slots - i

/-- The entry terminator passes the hoisted zero word into the `clear` block
    argument and preserves all other SSA bindings and allocations. -/
theorem veir_header_clear_transfer (blocks : Blocks) (arity : Nat) (entry : VeIRCore.Block)
    (code : ClearCode) (st : VeIRCore.State) (zero : Ref)
    (guard : blocks["clear"]? = some code.guard) (zeroRead : st.integer w64 zero = .ok 0)
    (branch : entry.term = .br ⟨"clear", [zero]⟩) :
    let next : VeIRCore.State := {st with values := st.values.insert "%clearIndex" (.int w64 0)}
    step blocks arity ⟨entry, entry.body.size, st⟩ = .ok (.next ⟨code.guard, 0, next⟩) ∧
      next.integer w64 (VeIR.intRef "%clearIndex") = .ok 0 ∧ next.memory = st.memory ∧
      ∀ name, name ≠ "%clearIndex" → next.values[name]? = st.values[name]? := by
  have edge := transfer_integer (s := st) guard (show code.guard.args = [VeIR.intRef "%clearIndex"] from rfl)
    rfl zeroRead
  refine ⟨?_, integer_insert st w64 (VeIR.intRef "%clearIndex") 0 rfl, rfl, ?_⟩
  · simp [step, branch, edge, VeIR.intRef, bind, Except.bind, pure, Except.pure]
  · intro name other
    simp [Std.HashMap.getElem?_insert, Ne.symm other]

end Silmaril.Proofs.Machine.BNIL.VeIRSound
