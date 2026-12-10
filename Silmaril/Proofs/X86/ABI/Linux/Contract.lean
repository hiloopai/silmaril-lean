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

end Silmaril.X86.ABI.Linux.Contract.Proofs
