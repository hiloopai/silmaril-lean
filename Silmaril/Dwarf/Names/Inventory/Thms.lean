module

public import Silmaril.Dwarf.Names.Inventory.Defs
import Silmaril.Proofs.Dwarf.Names.Inventory

/-! # Exact coverage across independently read name-index contributions -/

public section
namespace Silmaril.Dwarf.Names.Inventory
open Index Links

theorem expected_iff (fs : List Fact) (k : Key) : k ∈ expected fs ↔ Required fs k :=
  Proofs.Dwarf.Names.Inventory.required fs k

variable {tabs : List Table} {c : Context} {obj fuel : Nat} {keys : List Key}

theorem collect_iff (links : ∀ tab ∈ tabs, Linked c obj tab)
    (ok : collect c.info.catalog obj (claims tabs) = .ok keys) (k : Key) :
    k ∈ keys ↔ Found c obj tabs k :=
  Proofs.Dwarf.Names.Inventory.projected links ok k

/-- Exactness relative to the caller's list, including all ambiguous hits. -/
theorem verify_sound (ok : verify c obj tabs keys fuel = .ok ()) :
    (∀ tab ∈ tabs, Linked c obj tab) ∧ ∀ k, Found c obj tabs k ↔ k ∈ keys :=
  Proofs.Dwarf.Names.Inventory.verified ok

/-- Per-DIE coverage for effective attributes independently supplied by a producer. -/
theorem verify_required {fs : List Fact} (ok : verify c obj tabs (expected fs) fuel = .ok ())
    (k : Key) : Found c obj tabs k ↔ Required fs k :=
  ((verify_sound ok).2 k).trans (expected_iff fs k)

theorem verifyFacts_sound {fs : List Fact} (ok : verifyFacts c obj tabs fs fuel = .ok ()) :
    (∀ f ∈ fs, Info.knownTag .v5 f.tag) ∧ (∀ tab ∈ tabs, Linked c obj tab) ∧
      ∀ k, Found c obj tabs k ↔ Required fs k :=
  Proofs.Dwarf.Names.Inventory.facts ok

end Silmaril.Dwarf.Names.Inventory
