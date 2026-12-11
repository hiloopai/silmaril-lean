module

public import Silmaril.X86.ABI.SysV.Contract.Defs
public import Silmaril.X86.ABI.SysV.Thms
import Silmaril.Proofs.X86.ABI.SysV.Contract.Bridge

/-! Query fidelity, native contracts and the indirect-result frame for
the shared fixed and variadic System V adapters. -/

public section
namespace Silmaril.X86.ABI.SysV.Contract

open Silmaril.Machine.SystemV.Abi.Ffi (Call)

/-! ## Bounded slices -/

/-- Even a pointer nested in a by-value object prevents a negative
answer about overlap with any candidate target. -/
theorem target_overlap_unknown (t : Ty) (has : t.containsPointer = true) (b : ByteRange) :
    (target t).overlapsMem b = none := by
  simp [target, has, Footprint.overlapsMem, Ranges.test, Ranges.unknown]

theorem memory_known (rs : List Range) (b : ByteRange) :
    b ∈ (slices rs).memory.known ↔
      ∃ r ∈ rs, ∃ addr, r.source = .memory addr ∧ ByteRange.mk? addr r.bytes = some b :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.memory_known rs b

theorem register_known (rs : List Range) (b : RegRange width) :
    b ∈ (slices rs).registers.known ↔
      ∃ r ∈ rs, ∃ loc, r.source = .register loc ∧ registerSlice loc r.bytes = some b :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.register_known rs b

theorem memory_complete (rs : List Range) :
    (slices rs).memory.complete = true ↔ ∀ r ∈ rs, (slice r).memory.complete = true :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.memory_complete rs

theorem register_complete (rs : List Range) :
    (slices rs).registers.complete = true ↔ ∀ r ∈ rs, (slice r).registers.complete = true :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.register_complete rs

/-! ## Native semantics -/

theorem context_plan (s : Signature) (k : Context) (initial : State)
    (sp : k.sp = initial.machine.core.read .rsp) :
    k.plan s = s.atCall (k.call initial) :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.context_plan s k initial sp

theorem holds_iff {I : Type} (sig : I → Signature) (policy : Policy) (i : I)
    (c : Call) (args : Arguments (sig i)) (final : State) (v : ReturnValue (sig i)) :
    (adapter sig policy).Holds i c.initial (.ofCall c) args final v ↔
      Precondition (sig i) args c policy.unaliased ∧
        Postcondition (sig i) v c final policy.writes :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.holds_iff I sig policy i c args final v

theorem relates_iff {I : Type} (sig : I → Signature) (policy : Policy) (i : I)
    (initial final : State) (args : Arguments (sig i)) (v : ReturnValue (sig i)) :
    (adapter sig policy).Relates i initial args final v ↔
      ∃ c : Call, c.initial = initial ∧ Precondition (sig i) args c policy.unaliased ∧
        Postcondition (sig i) v c final policy.writes :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.relates_iff I sig policy i initial final args v

theorem holds_reads {I : Type} (sig : I → Signature) (policy : Policy) (i : I)
    (initial final : State) (k : Context) (args : Arguments (sig i)) (v : ReturnValue (sig i))
    (ok : (adapter sig policy).Holds i initial k args final v) :
    readArguments (sig i) (k.call initial) (tagsOf _ args.named) (tagsOf _ args.extras) =
        some args ∧
      readReturn (sig i) (k.call initial) final (resultTags _ v.value) = some v :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.holds_reads I sig policy i initial final k args v ok

/-! ## Typed queries and memory frame -/

theorem argument_encodes (read : Reader) (ts : List Ty) (vs : Values ts)
    (as : List Allocation) (i : Fin ts.length) (ok : ValuesAt read ts vs as) :
    ∃ rs, argument as i.val = slices rs ∧
      Encodes (ts.get i) (valueAt ts vs i) (gather read rs) :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.argument_encodes read ts vs as i ok

theorem named_encodes {I : Type} (sig : I → Signature) (policy : Policy) (i : I)
    (initial : State) (k : Context) (args : Arguments (sig i))
    (ok : (adapter sig policy).pre i initial k args) (j : Fin (sig i).named.length) :
    let t := (sig i).named.get j
    ∃ rs, (adapter sig policy).inputs i k args ⟨.named j, .read, dataRole t⟩ = slices rs ∧
      Encodes t (valueAt _ args.named j) (gather (readState initial) rs) :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.named_encodes I sig policy i initial k args ok j

theorem extra_encodes {I : Type} (sig : I → Signature) (policy : Policy) (i : I)
    (initial : State) (k : Context) (args : Arguments (sig i))
    (ok : (adapter sig policy).pre i initial k args) (j : Fin (sig i).mode.extras.length) :
    let t := (sig i).mode.extras.get j
    ∃ rs, (adapter sig policy).inputs i k args ⟨.extra j, .read, dataRole t⟩ = slices rs ∧
      Encodes t (valueAt _ args.extras j) (gather (readState initial) rs) :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.extra_encodes I sig policy i initial k args ok j

theorem result_locations (p : Plan) (storage : Option Nat) (rs : List Range)
    (ok : p.resultRanges storage = .ok rs) : resultData p storage = slices rs :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.result_locations p storage rs ok

theorem result_encodes {I : Type} (sig : I → Signature) (policy : Policy) (i : I)
    (initial final : State) (k : Context) (args : Arguments (sig i)) (v : ReturnValue (sig i))
    (ok : (adapter sig policy).post i initial k args final v)
    (t : Ty) (eq : (sig i).result = some t) :
    ∃ rs, (adapter sig policy).outputs i k args v ⟨.result, .write, dataRole t⟩ = slices rs ∧
      Encodes t (cast (congrArg ResultType eq) v.value) (gather (observeOutput final) rs) :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.result_encodes
    I sig policy i initial final k args v ok t eq

theorem hidden_writes (p : Plan) (c : Call) (policy : Policy)
    (entry : SretAt p c policy.unaliased) :
    let mem := (hidden p c.resultStorage .after .pointee).memory
    mem.complete = true ∧ ∀ x, p.resultWrites c.resultStorage x ↔
      ∃ b ∈ mem.known, b.Contains x :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.hidden_writes p c policy entry

theorem holds_frame {I : Type} (sig : I → Signature) (policy : Policy) (i : I)
    (initial final : State) (k : Context) (args : Arguments (sig i)) (v : ReturnValue (sig i))
    (ok : (adapter sig policy).Holds i initial k args final v) :
    let mem := ((adapter sig policy).outputs i k args v ⟨.sret, .write, .pointee⟩).memory
    mem.complete = true ∧ initial.machine.memory.WritesWithin final.machine.memory
      (fun x => policy.writes x ∨ ∃ b ∈ mem.known, b.Contains x) :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.holds_frame I sig policy i initial final k args v ok

theorem vaLocations_encodes {t : Ty} {ts : List Ty} (h : VaHandle (t :: ts))
    (read : Reader) (v : t.Value) (next : VaHandle ts) (ok : VaArgAt h read v next) :
    ∃ rs, vaLocations h = slices rs ∧ Encodes t v (gather read rs) :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.vaLocations_encodes t ts h read v next ok

theorem variadic_reads (policy : Policy) (s : Variadic) (initial : State) (k : Context)
    (args : Arguments s.val) (ok : (variadic policy).pre s initial k args)
    (p : Plan) (planned : k.plan s.val = .ok p) (save : Nat) (after : Reader)
    (saved : SavedFor (readState initial) after save p.extras)
    (base : save < 2 ^ 64) (endAddr : p.finish.overflow < 2 ^ 64) :
    (vaStart s.val (k.sp.toNat + Silmaril.X86.sysv64.linkSize) save).bind
      (vaReadAll after s.val.mode.extras (tagsOf _ args.extras)) =
        some (args.extras, p.finish.va save) :=
  @Silmaril.Proofs.X86.ABI.SysV.Contract.variadic_reads
    policy s initial k args ok p planned save after saved base endAddr

end Silmaril.X86.ABI.SysV.Contract
