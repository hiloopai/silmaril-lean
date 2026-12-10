module

public import Silmaril.X86.CPUID.Specs.Range.Defs

public section
namespace Silmaril.X86.CPUID.Specs

theorem observe_implement (f : (q : TypedQuery) → TypedResult q) : observe (implement f) = f :=
  rfl

theorem implement_observe (c : CPUIDImplementation) : implement (observe c) = c := rfl

variable {p : QueryPolicy} {m : Maxima} {l x : UInt32} {q : CPUIDQuery} {c : Oracle}

theorem basic_independent (h : classify l = .basic) (e : Option UInt32) :
    p.inRange { m with extended := e } l = p.inRange m l := by
  simp [QueryPolicy.inRange, h]

theorem extended_independent (h : classify l = .extended) :
    p.inRange { m with basic := x } l = p.inRange m l := by
  simp [QueryPolicy.inRange, h]

theorem highBit_classes : highBit l ↔ classify l = .extended ∨ classify l = .customHigh := by
  unfold classify
  split <;> split <;> simp_all
  split <;> simp

theorem QueryPolicy.supports_bounded (h : p.subleaves q.leaf = .upTo x) :
    p.supports c q ↔ p.inRange (p.reported c) q.leaf ∧ q.subleaf ≤ x := by
  simp [QueryPolicy.supports, QueryPolicy.admits, h, SubleafPolicy.admits]

theorem QueryPolicy.read?_some {w} :
    p.read? c q = some w ↔ p.supports c q ∧ c q = w := by
  simp [QueryPolicy.read?]

theorem Lawful.supports_iff {f} (h : Lawful p m f c) :
    p.supports c q ↔ p.inRange m q.leaf ∧ (p.subleaves q.leaf).admits q.subleaf := by
  simp [QueryPolicy.supports, QueryPolicy.admits, h.reports]

theorem Lawful.fallback_of_unsupported {f} (h : Lawful p m f c) (hq : p.supports c q = false) :
    (f q).holds c q :=
  h.unavailable q (by simpa [QueryPolicy.supports, h.reports] using hq)

theorem QueryPolicy.complete_ignores (i : UInt32) (hr : p.inRange m l)
    (hi : p.subleaves l = .ignored) :
    p.complete m c ⟨l, i⟩ = p.complete m c ⟨l, 0⟩ := by
  simp [QueryPolicy.complete, QueryPolicy.admits, hr, hi, SubleafPolicy.admits]

theorem QueryPolicy.complete_lawful (hr : p.reported (p.complete m c) = m)
    (hb : classify m.basic = .basic) (h0 : p.subleaves 0 = .ignored)
    (he : m.extended.isSome → p.subleaves 0x80000000 = .ignored) :
    Lawful p m (fun _ => .zero) (p.complete m c) :=
  ⟨hr, hb, h0, he, fun _ i => complete_ignores i,
   fun q h => by simp [Fallback.holds, QueryPolicy.complete, h]⟩

theorem highBit_eq_testBit : highBit l = l.toNat.testBit 31 := by
  have hb : l.toNat < 4294967296 := l.toNat_lt_size
  simp only [highBit, Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
  omega

theorem QueryPolicy.reports_extended :
    (p.reported c).extended = some x ↔
      p.probeExtended ∧ classify x = .extended ∧ (c ⟨0x80000000, 0⟩).eax = x := by
  simp [QueryPolicy.reported]
  grind

theorem QueryPolicy.observe?_words (d : CPUIDImplementation) (t : TypedQuery) :
    (p.observe? d t).map TypedResult.words = p.read? d.result t.raw := by
  unfold QueryPolicy.observe? QueryPolicy.read?
  split <;> rfl

end Silmaril.X86.CPUID.Specs
