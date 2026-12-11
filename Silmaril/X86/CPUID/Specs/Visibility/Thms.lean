module

public import Silmaril.X86.CPUID.Specs.Visibility.Defs
import Silmaril.Proofs.X86.CPUID.Specs.Visibility.Maxval

public section
namespace Silmaril.X86.CPUID.Specs

variable {p : QueryPolicy} {c u : Oracle} {s : MSRState} {q : CPUIDQuery}

namespace LeafGate

variable {v w : LeafGate}

theorem restrict_supports :
    (v.restrict s p).supports c q = (v.query s q && p.supports c q) := by
  cases h : v s q.leaf <;> simp [query, restrict, QueryPolicy.supports, QueryPolicy.admits,
    QueryPolicy.inRange, QueryPolicy.reported, h, SubleafPolicy.admits]

theorem restrict_read :
    (v.restrict s p).read? c q = visibleRead? v.query s p c q := by
  simp [QueryPolicy.read?, visibleRead?, restrict_supports, ite_and]

theorem requiresBit_supports {group addr bit} (h : group q.leaf = true) :
    ((requiresBit group addr bit).restrict s p).supports c q ↔
      s.setBitAt addr bit ∧ p.supports c q := by
  simp [restrict_supports, query, requiresBit, h]

theorem restrict_inter :
    (v.inter w).restrict s p = v.restrict s (w.restrict s p) := by
  simp [inter, restrict, ite_and]

theorem restrict_idem : v.restrict s (v.restrict s p) = v.restrict s p := by
  rw [← restrict_inter]
  simp [restrict, inter]

theorem respected_inter :
    (v.inter w).respected p s = (v.respected p s).inter (w.respected p s) := by
  funext d
  simp [respected, query, inter, BundleSpec.inter, forall_and]

theorem read_of_respected (h : v.respected p s c) :
    (v.restrict s p).read? c q = p.read? c q := by
  by_cases hc : p.supports c q = true
  · simp [QueryPolicy.read?, restrict_supports, hc, h q hc]
  · simp [QueryPolicy.read?, restrict_supports, hc]

end LeafGate

namespace GoldmontMaxval

/-- For every basic query, the candidate's own advertised support is exactly
the baseline support intersected with the MSR gate. -/
theorem Matches.support_iff (h : Matches p u s c) (hb : classify q.leaf = .basic) :
    p.supports c q ↔ p.supports u q ∧ gate s q.leaf :=
  Silmaril.Proofs.X86.CPUID.Specs.maxval_support h hb

theorem Matches.respects (h : Matches p u s c) : gate.respected p s c := by
  intro input hs
  by_cases hb : classify input.leaf = .basic
  · exact ((h.support_iff hb).mp hs).2
  · simp [LeafGate.query, gate, hb]

theorem Matches.read_hidden (h : Matches p u s c) (hl : limited s)
    (hb : classify q.leaf = .basic) (hh : 2 < q.leaf) :
    p.read? c q = none := by
  rw [← LeafGate.read_of_respected h.respects, LeafGate.restrict_read]
  have hn : ¬ q.leaf ≤ 2 := Nat.not_le_of_gt hh
  simp [visibleRead?, LeafGate.query, gate, hl, hb, hn]

/-- The actual maximum already enforces the gate, so imposing its visibility
constraint again eliminates no additional models. -/
theorem constrain_respects (B : BundleSpec) :
    constrain (gate.respected p) s (constrain (Matches p u) s B) =
      constrain (Matches p u) s B := by
  funext d
  exact propext ⟨fun h => h.1, fun h => ⟨h, h.2.respects⟩⟩

end GoldmontMaxval
end Silmaril.X86.CPUID.Specs
