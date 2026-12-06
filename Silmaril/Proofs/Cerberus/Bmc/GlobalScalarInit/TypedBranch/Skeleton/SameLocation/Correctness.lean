module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.SameLocation.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.SameLocation

open MemoryAssertions (Row)

private theorem rhs_true (v : Valuation) (a b : Nat) (ar br : Bool) (base : Int)
    (ha : v.baseIndex a = base) (hb : v.baseIndex b = base)
    (hmaxa : v.maxIndex a = base + 3) (hmaxb : v.maxIndex b = base + 3) :
    (rhs a b ar br).eval v = true := by
  have span : base ≤ base + 3 := by omega
  cases ar <;> cases br <;> simp [rhs, inside, Formula.eval, Valuation.index, ha, hb, hmaxa, hmaxb, span]

theorem sameLocPairProof {m : MemoryAssertions.Capture} {c : Capture} (l : Linked m c) (v : Valuation)
    (sat : Holds v c) (base : Int)
    (a b : Nat) (ha : a ∈ m.rows.map Row.aid) (hb : b ∈ m.rows.map Row.aid)
    (ea : v.baseIndex a = base ∧ v.maxIndex a = base + 3)
    (eb : v.baseIndex b = base ∧ v.maxIndex b = base + 3) : v.sameLoc a b = true := by
  obtain ⟨p,mem,ends⟩ := List.mem_map.mp (l.covers a ha b hb)
  have a' : p.firstId = a := congrArg Prod.fst ends
  have b' : p.secondId = b := congrArg Prod.snd ends
  have h := sat p mem
  rw [(l.exact p mem).2] at h
  unfold expected at h
  cases h₁ : m.rows.find? (·.aid == p.firstId) <;> simp [h₁] at h
  rename_i ra
  cases h₂ : m.rows.find? (·.aid == p.secondId) <;> simp [h₂] at h
  rename_i rb
  simpa [a', b', Formula.eval, rhs_true v a b ra.read rb.read base ea.1 eb.1 ea.2 eb.2] using h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.SameLocation
