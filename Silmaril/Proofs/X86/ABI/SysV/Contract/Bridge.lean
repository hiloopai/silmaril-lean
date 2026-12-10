module

public import Silmaril.X86.ABI.SysV.Contract.Defs
import Silmaril.X86.ABI.SysV.Thms

public section
namespace Silmaril.Proofs.X86.ABI.SysV.Contract

open Silmaril.X86.ABI Silmaril.X86.ABI.SysV Silmaril.X86.ABI.SysV.Contract
open Silmaril.Machine.SystemV.Abi.Ffi (Call)

private theorem mem_option {α : Type} (x : α) (o : Option α) :
    x ∈ (Ranges.ofOption o).known ↔ o = some x := by
  cases o <;> simp [Ranges.ofOption, Ranges.exact, Ranges.unknown, eq_comm]

theorem memory_known (rs : List Range) (b : ByteRange) :
    b ∈ (slices rs).memory.known ↔
      ∃ r ∈ rs, ∃ addr, r.source = .memory addr ∧ ByteRange.mk? addr r.bytes = some b := by
  induction rs with
  | nil => simp [slices, Footprint.empty, Ranges.empty, Ranges.exact]
  | cons r rs ih =>
    simp only [slices, Footprint.append, Ranges.append, List.mem_append, ih, List.mem_cons]
    cases hs : r.source <;>
      simp [slice, hs, mem_option, Ranges.empty, Ranges.exact, or_and_right, exists_or]

theorem register_known (rs : List Range) (b : RegRange width) :
    b ∈ (slices rs).registers.known ↔
      ∃ r ∈ rs, ∃ loc, r.source = .register loc ∧ registerSlice loc r.bytes = some b := by
  induction rs with
  | nil => simp [slices, Footprint.empty, Ranges.empty, Ranges.exact]
  | cons r rs ih =>
    simp only [slices, Footprint.append, Ranges.append, List.mem_append, ih, List.mem_cons]
    cases hs : r.source <;>
      simp [slice, hs, mem_option, Ranges.empty, Ranges.exact, or_and_right, exists_or]

theorem context_plan (s : Signature) (k : Context) (initial : State)
    (sp : k.sp = initial.machine.core.read .rsp) :
    k.plan s = s.atCall (k.call initial) := by
  simp only [Context.plan, Signature.atCall, entrySP, Context.call, sp]

theorem holds_iff {I : Type} (sig : I → Signature) (policy : Policy) (i : I)
    (c : Call) (args : Arguments (sig i)) (final : State) (v : ReturnValue (sig i)) :
    (adapter sig policy).Holds i c.initial (.ofCall c) args final v ↔
      Precondition (sig i) args c policy.unaliased ∧
        Postcondition (sig i) v c final policy.writes := by
  simp [Silmaril.X86.ABI.Contract.Holds, adapter, Context.ofCall, Context.call]

theorem holds_reads {I : Type} (sig : I → Signature) (policy : Policy) (i : I)
    (initial final : State) (k : Context) (args : Arguments (sig i)) (v : ReturnValue (sig i))
    (ok : (adapter sig policy).Holds i initial k args final v) :
    readArguments (sig i) (k.call initial) (tagsOf _ args.named) (tagsOf _ args.extras) =
        some args ∧
      readReturn (sig i) (k.call initial) final (resultTags _ v.value) = some v :=
  ⟨precondition_reads _ _ _ _ ok.1.2, postcondition_reads _ _ _ _ _ ok.2.2⟩

theorem hidden_writes (p : Plan) (c : Call) (policy : Policy)
    (entry : SretAt p c policy.unaliased) :
    let mem := (hidden p c.resultStorage .after .pointee).memory
    mem.complete = true ∧ ∀ x, p.resultWrites c.resultStorage x ↔
      ∃ b ∈ mem.known, b.Contains x := by
  cases hr : p.result with
  | void | direct =>
    simp [Silmaril.X86.ABI.SysV.Contract.hidden, hr, Plan.resultWrites, Footprint.empty, Ranges.empty, Ranges.exact]
  | indirect size align =>
    simp only [SretAt, hr] at entry
    obtain ⟨addr, storage, rdi, hi, _⟩ := entry
    have lo : addr < 2 ^ 64 := rdi ▸ (c.initial.machine.core.read .rdi).isLt
    have range : ByteRange.mk? addr size = some ⟨addr, size, lo, hi⟩ := dite_eq_left ⟨lo, hi⟩
    simp [Silmaril.X86.ABI.SysV.Contract.hidden, resultData, Plan.resultWrites, hr, storage,
      range, Ranges.ofOption, Ranges.exact, Span.Contains, Span.stop]

theorem holds_frame {I : Type} (sig : I → Signature) (policy : Policy) (i : I)
    (initial final : State) (k : Context) (args : Arguments (sig i)) (v : ReturnValue (sig i))
    (ok : (adapter sig policy).Holds i initial k args final v) :
    let mem := ((adapter sig policy).outputs i k args v ⟨.sret, .write, .pointee⟩).memory
    mem.complete = true ∧ initial.machine.memory.WritesWithin final.machine.memory
      (fun x => policy.writes x ∨ ∃ b ∈ mem.known, b.Contains x) := by
  obtain ⟨⟨sp, p, entry⟩, _, q, plan, _, _, _, frame⟩ := ok
  have eq : p = q := Except.ok.inj (entry.planned.symm.trans plan)
  subst q
  have planned := (context_plan (sig i) k initial sp).trans entry.planned
  have writes := hidden_writes p (k.call initial) policy entry.sret
  simp only [adapter, locations, direction, ne_eq, not_true_eq_false, ↓reduceIte, planned,
    fieldLocations]
  refine ⟨writes.1, frame.1, fun x outside => frame.2 x ?_⟩
  intro inside
  exact outside (inside.imp_right (writes.2 x).mp)

theorem vaLocations_encodes {t : Ty} {ts : List Ty} (h : VaHandle (t :: ts))
    (read : Reader) (v : t.Value) (next : VaHandle ts) (ok : VaArgAt h read v next) :
    ∃ rs, vaLocations h = slices rs ∧ Encodes t v (gather read rs) := by
  have hv := vaArg_ranges h read v next ok
  cases hr : vaRanges h with
  | none => rw [hr] at hv; exact False.elim hv
  | some rs =>
    rw [hr] at hv
    exact ⟨rs, by simp only [vaLocations, hr], hv⟩

private theorem data_not_target (t : Ty) : dataRole t ≠ .pointee := by
  cases t <;> simp [dataRole]

theorem argument_encodes (read : Reader) (ts : List Ty) (vs : Values ts)
    (as : List Allocation) (i : Fin ts.length) (ok : ValuesAt read ts vs as) :
    ∃ rs, argument as i.val = slices rs ∧
      Encodes (ts.get i) (valueAt ts vs i) (gather read rs) := by
  induction ts generalizing as with
  | nil => exact Fin.elim0 i
  | cons t ts ih =>
    cases as with
    | nil => exact False.elim ok
    | cons a rest =>
      obtain ⟨v, vs⟩ := vs
      obtain ⟨one, tail⟩ := ok
      obtain ⟨i, bound⟩ := i
      cases i with
      | zero =>
        unfold Allocation.image at one
        cases hr : a.ranges with
        | error _ => rw [hr] at one; exact False.elim one
        | ok rs =>
          rw [hr] at one
          exact ⟨rs, by simp [argument, hr, ofRanges], one⟩
      | succ j =>
        exact ih vs rest ⟨j, Nat.lt_of_succ_lt_succ bound⟩ tail

theorem named_encodes {I : Type} (sig : I → Signature) (policy : Policy) (i : I)
    (initial : State) (k : Context) (args : Arguments (sig i))
    (ok : (adapter sig policy).pre i initial k args) (j : Fin (sig i).named.length) :
    let t := (sig i).named.get j
    ∃ rs, (adapter sig policy).inputs i k args ⟨.named j, .read, dataRole t⟩ = slices rs ∧
      Encodes t (valueAt _ args.named j) (gather (readState initial) rs) := by
  obtain ⟨sp, p, entry⟩ := ok
  have planned := (context_plan (sig i) k initial sp).trans entry.planned
  simp only [adapter, locations, direction, ne_eq, not_true_eq_false, ↓reduceIte, planned,
    fieldLocations, parameter, data_not_target, and_self]
  exact argument_encodes _ _ _ _ j entry.named

theorem extra_encodes {I : Type} (sig : I → Signature) (policy : Policy) (i : I)
    (initial : State) (k : Context) (args : Arguments (sig i))
    (ok : (adapter sig policy).pre i initial k args) (j : Fin (sig i).mode.extras.length) :
    let t := (sig i).mode.extras.get j
    ∃ rs, (adapter sig policy).inputs i k args ⟨.extra j, .read, dataRole t⟩ = slices rs ∧
      Encodes t (valueAt _ args.extras j) (gather (readState initial) rs) := by
  obtain ⟨sp, p, entry⟩ := ok
  have planned := (context_plan (sig i) k initial sp).trans entry.planned
  simp only [adapter, locations, direction, ne_eq, not_true_eq_false, ↓reduceIte, planned,
    fieldLocations, parameter, data_not_target, and_self]
  exact argument_encodes _ _ _ _ j entry.extras

theorem result_locations (p : Plan) (storage : Option Nat) (rs : List Range)
    (ok : p.resultRanges storage = .ok rs) : resultData p storage = slices rs := by
  cases hr : p.result <;> cases storage <;>
    simp [Plan.resultRanges, hr] at ok
  all_goals
    subst rs
    simp [resultData, Plan.resultRanges, hr, ofRanges, slices, slice, Footprint.append,
      Footprint.empty, Ranges.append, Ranges.empty, Ranges.exact]

private theorem result_at_encodes (p : Plan) (c : Call) (final : State)
    (r : Option Ty) (v : ResultType r) (ok : ResultAt p c final r v)
    (t : Ty) (eq : r = some t) :
    ∃ rs, p.resultRanges c.resultStorage = .ok rs ∧
      Encodes t (cast (congrArg ResultType eq) v) (gather (observeOutput final) rs) := by
  subst r
  have enc := ok.1
  cases hr : p.resultRanges c.resultStorage with
  | error _ => rw [hr] at enc; exact False.elim enc
  | ok rs => rw [hr] at enc; exact ⟨rs, rfl, enc⟩

theorem result_encodes {I : Type} (sig : I → Signature) (policy : Policy) (i : I)
    (initial final : State) (k : Context) (args : Arguments (sig i)) (v : ReturnValue (sig i))
    (ok : (adapter sig policy).post i initial k args final v)
    (t : Ty) (eq : (sig i).result = some t) :
    ∃ rs, (adapter sig policy).outputs i k args v ⟨.result, .write, dataRole t⟩ = slices rs ∧
      Encodes t (cast (congrArg ResultType eq) v.value) (gather (observeOutput final) rs) := by
  obtain ⟨sp, p, plan, _, _, result, _⟩ := ok
  have planned := (context_plan (sig i) k initial sp).trans plan
  obtain ⟨rs, hr, enc⟩ := result_at_encodes _ _ _ _ _ result t eq
  refine ⟨rs, ?_, enc⟩
  simp only [adapter, locations, direction, ne_eq, not_true_eq_false, ↓reduceIte, planned,
    fieldLocations, eq, data_not_target]
  exact result_locations p k.storage rs hr

theorem memory_complete (rs : List Range) :
    (slices rs).memory.complete = true ↔ ∀ r ∈ rs, (slice r).memory.complete = true := by
  induction rs with
  | nil => simp [slices, Footprint.empty, Ranges.empty, Ranges.exact]
  | cons r rs ih => simp [slices, Footprint.append, Ranges.append, ih]

theorem register_complete (rs : List Range) :
    (slices rs).registers.complete = true ↔ ∀ r ∈ rs, (slice r).registers.complete = true := by
  induction rs with
  | nil => simp [slices, Footprint.empty, Ranges.empty, Ranges.exact]
  | cons r rs ih => simp [slices, Footprint.append, Ranges.append, ih]

theorem relates_iff {I : Type} (sig : I → Signature) (policy : Policy) (i : I)
    (initial final : State) (args : Arguments (sig i)) (v : ReturnValue (sig i)) :
    (adapter sig policy).Relates i initial args final v ↔
      ∃ c : Call, c.initial = initial ∧ Precondition (sig i) args c policy.unaliased ∧
        Postcondition (sig i) v c final policy.writes := by
  constructor
  · rintro ⟨k, ⟨_, pre⟩, _, post⟩
    exact ⟨k.call initial, rfl, pre, post⟩
  · rintro ⟨c, rfl, native⟩
    exact ⟨Context.ofCall c, (holds_iff sig policy i c args final v).mpr native⟩

private theorem bind_ok {α β : Type} (m : Except String α) (f : α → Except String β)
    (b : β) (h : m.bind f = .ok b) : ∃ a, f a = .ok b := by
  cases m with
  | error _ => contradiction
  | ok a => exact ⟨a, h⟩

private theorem variadic_plan (s : Variadic) (k : Context) (p : Plan)
    (ok : k.plan s.val = .ok p) : p.variadic = true := by
  unfold Context.plan Signature.plan at ok
  obtain ⟨_, h⟩ := bind_ok _ _ _ ok
  obtain ⟨_, h⟩ := bind_ok _ _ _ h
  obtain ⟨_, h⟩ := bind_ok _ _ _ h
  obtain ⟨_, h⟩ := bind_ok _ _ _ h
  cases h
  change (match s.val.mode with | .fixed => false | .variadic _ => true) = true
  rw [s.property]

theorem variadic_reads (policy : Policy) (s : Variadic) (initial : State) (k : Context)
    (args : Arguments s.val) (ok : (variadic policy).pre s initial k args)
    (p : Plan) (planned : k.plan s.val = .ok p) (save : Nat) (after : Reader)
    (saved : SavedFor (readState initial) after save p.extras)
    (base : save < 2 ^ 64) (endAddr : p.finish.overflow < 2 ^ 64) :
    (vaStart s.val (k.sp.toNat + Silmaril.X86.sysv64.linkSize) save).bind
      (vaReadAll after s.val.mode.extras (tagsOf _ args.extras)) =
        some (args.extras, p.finish.va save) := by
  obtain ⟨sp, q, entry⟩ := ok
  have pq := (context_plan s.val k initial sp).trans entry.planned
  have eq : q = p := Except.ok.inj (pq.symm.trans planned)
  subst q
  rw [sp]
  exact entry_reads _ _ _ _ _ entry (variadic_plan s k p planned) save after saved base endAddr

end Silmaril.Proofs.X86.ABI.SysV.Contract
