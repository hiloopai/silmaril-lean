module

public import Silmaril.X86.ABI.Linux.Contract
public import Silmaril.X86.ABI.Linux.Thms

public section

namespace Silmaril.X86.ABI.Linux.Contract.Proofs

theorem bare_pre_iff (s : Signature) (st : State) (k : Limits) (a : Arguments s) :
    bare.pre s st k a ↔ selector s.mode.entry st = some s ∧
      decode s (observe s.mode.entry st) = a := by
  unfold bare Arguments.Represents dispatch selector
  cases h : select s.mode.entry (observe s.mode.entry st).eax with
  | none => simp [h]
  | some t =>
    simp only [h, Call.known.injEq, Option.some.injEq]
    by_cases ht : t = s
    · subst t; simp
    · simp [ht]

theorem full_unique {s : Signature} {b a : MState} {k : Limits}
    {p p' : Precondition s} {r r' : Postcondition s}
    (h : full.Holds s b k p a r) (h' : full.Holds s b k p' a r') :
    p = p' ∧ r = r' := by
  have hx := (bare_pre_iff s b.core k p.args).mp h.1.1
  have hx' := (bare_pre_iff s b.core k p'.args).mp h'.1.1
  have he := hx.2.symm.trans hx'.2
  have hr : r.result = r'.result := Option.some.inj (h.2.1.symm.trans h'.2.1)
  constructor
  · rw [← h.1.2, ← h'.1.2, he]
  · rw [← h.2.2, ← h'.2.2, he, hr]

theorem lowBits_exact (reg : Reg) (n : Nat) (hn : n ≤ 64) :
    (lowBits reg n).complete = true ∧
    (lowBits reg n).known.map (fun r => (r.reg, r.bits.base, r.bits.size)) =
      if n = 0 then [] else [(reg, 0, n)] := by
  by_cases h : n = 0
  · simp [lowBits, h, Ranges.empty, Ranges.exact]
  · simp [lowBits, h, RegRange.mk?, ABI.Span.mk?, width, hn, Ranges.ofOption, Ranges.exact]

private theorem bytes_fit {m : Mode} (a : Area m) :
    a.span.base < 2^64 ∧ a.span.base + a.span.size ≤ 2^64 := by
  have bound : m.addressLimit ≤ 2^64 := by cases m <;> decide
  have := a.span.fits
  have := a.span.positive
  omega

theorem byteRanges_exact {m : Mode} (xs : List (Area m)) :
    (byteRanges xs).complete = true ∧
    (byteRanges xs).known.map (fun r => (r.base, r.size)) =
      xs.map (fun a => (a.span.base, a.span.size)) := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons a xs ih =>
    simp only [byteRanges, ByteRange.mk?, ABI.Span.mk?, bytes_fit a]
    simp [Ranges.ofOption, Ranges.exact, Ranges.append, ih.1, ih.2]

theorem unresolved_overlap {m : Mode} {tree : Linux.Footprint m} {issue : Obligation}
    (h : issue ∈ tree.issues) (i : Slot) (d : ABI.Direction) (r : ByteRange)
    (regs : Ranges (RegRange width)) :
    (ABI.Footprint.mk regs (userObjects tree ⟨.operand i, d, .pointee⟩)).overlapsMem r ≠
      some false := by
  have hn : tree.issues.isEmpty = false := by
    cases hi : tree.issues with
    | nil => simp [hi] at h
    | cons => rfl
  simp [ABI.Footprint.overlapsMem, Ranges.test, userObjects, hn]

theorem full_step_iff (s : Signature) (b a : MState) :
    full.Step s b a ↔ bare.Step s b.core a.core := by
  constructor
  · rintro ⟨p, r, k, hp, hr⟩
    exact ⟨p.args, r.result, k, hp.1, hr.1⟩
  · rintro ⟨x, y, k, hx, hy⟩
    exact ⟨x.pre (.ofMemory b.memory .read) k,
      x.post y (.ofMemory b.memory .read) (.written b.memory a.memory) k,
      k, ⟨hx, rfl⟩, ⟨hy, rfl⟩⟩

theorem frame_of_writeBytes {m : Mode} {tree : Linux.Footprint m} {before after : Process.Memory}
    (complete : (logicalWrites tree).complete = true) {span : ByteRange}
    (known : span ∈ (logicalWrites tree).known) {bytes : Bytes} (fits : bytes.length ≤ span.size)
    (h : before.writeBytes span.base bytes = some after) :
    LogicalFrame tree before after := by
  have bounded := (Process.Memory.writesOnly_iff_writesWithin _ _ _ _).mp
    (Process.Memory.writeBytes_writesOnly h)
  refine ⟨complete, bounded.mono ?_⟩
  intro p hp
  refine ⟨span, known, ?_⟩
  unfold ABI.Span.Contains ABI.Span.stop
  omega

private theorem outside_writes {m : Mode} {tree : Linux.Footprint m} {probe : ByteRange}
    (h : writeOverlap tree probe = some false) {p : Nat} (hp : probe.Contains p) :
    ¬ ∃ r ∈ (logicalWrites tree).known, r.Contains p := by
  rintro ⟨r, mem, hr⟩
  have overlap : r.Overlaps probe := by
    unfold ABI.Span.Contains at hp hr
    unfold ABI.Span.Overlaps
    omega
  have hit : (logicalWrites tree).known.any (fun t => decide (t.Overlaps probe)) = true :=
    List.any_eq_true.mpr ⟨r, mem, decide_eq_true overlap⟩
  simp [writeOverlap, Ranges.test, hit] at h

theorem frame_byte {m : Mode} {tree : Linux.Footprint m} {before after : Process.Memory}
    (frame : LogicalFrame tree before after) {probe : ByteRange}
    (h : writeOverlap tree probe = some false) {p : Nat} (hp : probe.Contains p) :
    after.bytes.get? p = before.bytes.get? p := by
  exact frame.2.2 p (outside_writes h hp)

theorem frame_readWith {m : Mode} {tree : Linux.Footprint m} {before after : Process.Memory}
    (frame : LogicalFrame tree before after) {probe : ByteRange}
    (h : writeOverlap tree probe = some false) (access : Process.Access) :
    after.readWith access probe.base probe.size = before.readWith access probe.base probe.size := by
  apply frame.2.readWith
  intro offset bound
  apply outside_writes h
  unfold ABI.Span.Contains ABI.Span.stop
  omega

end Silmaril.X86.ABI.Linux.Contract.Proofs
