module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardValue.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardValue

open GuardBinding GuardBinding.Semantics

theorem normalizedProof (z k : Int) : normalized z k = decide (z = k) := by
  by_cases h : z = k <;> simp [normalized,bit,h]

theorem valueProof (s : Site) (lo hi z : Int) (h0 : lo ≤ 0) (h1 : 1 ≤ hi)
    (hz : Decision.InRange lo hi z) (hk : Decision.InRange lo hi s.literal) :
    s.value lo hi (.specified z) = some (decide (z = s.literal)) := by
  simp [Site.value,h0,h1,hz,hk,normalizedProof]

theorem guardPairProof (v : Valuation) (outer : Bool) (e : Silmaril.Logic.Smt.SE)
    (h : eval v 63 e = some (.bool outer)) (b : Bool)
    (g : GuardBinding.Capture) (k : Int) (read : Silmaril.Logic.Smt.SE)
    (m : Decision.Matches g k read) (hg : observe v g.positive = some (.bool b)) :
    observe v (conj g.positive e) = some (.bool (b && outer)) ∧
    observe v (conj (neg g.positive) e) = some (.bool (!b && outer)) := by
  have name := m.2.1
  rw [name] at hg ⊢
  simp [observe,conj,neg,eval,h,Decision.bv,Decision.const,Decision.app] at hg ⊢
  obtain ⟨a,ha,hb⟩ := hg
  simp [ha,hb,Value.asBool]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardValue
