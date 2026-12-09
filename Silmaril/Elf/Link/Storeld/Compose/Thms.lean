module

public import Silmaril.Elf.Link.Storeld.Compose.Defs
import Silmaril.Proofs.Elf.Link.Storeld.Compose.Link

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld

open Silmaril.Elf.Link.Dyn.Proc (PState)

theorem Closure.separation_inv {c : Closure} {M : c.Components} {s : PState} :
    (c.separation M).Inv s ↔ c.Invariants M s :=
  Silmaril.Proofs.Elf.Link.Storeld.separation_inv

/-- Link any certified entry of the closure. The resulting run takes only
Open9 steps. Matching import contracts are discharged through the earlier
nodes in the topological order. -/
theorem Closure.link {c : Closure} {M : c.Components} {scratch : Nat → Prop}
    (proofs : ∀ i, (M i).Verified (c.node i).file scratch)
    (matching : c.Matches M) (stack : c.ScratchApart scratch)
    {i : c.Index} {off : Nat} {s : PState}
    (loaded : StoreldLoaded c s.m) (inv : (c.separation M).Inv s)
    (entry : (c.node i).image.EntryAt off)
    (pc : s.m.core.rip = (c.node i).base + BitVec.ofNat 64 off)
    (pre : ((M i).exports off).Requires s) :
    c.Runs M scratch i s (((M i).exports off).Ensures s) :=
  Silmaril.Proofs.Elf.Link.Storeld.link proofs matching stack loaded inv entry pc pre

/-- The root executable's STORELD1 entry. The launch supplies an ordinary
Open9 state satisfying the post-load relation and the entry precondition. -/
theorem Closure.link_root {c : Closure} {M : c.Components} {scratch : Nat → Prop}
    (proofs : ∀ i, (M i).Verified (c.node i).file scratch)
    (matching : c.Matches M) (stack : c.ScratchApart scratch) {s : PState}
    (loaded : StoreldLoaded c s.m) (inv : (c.separation M).Inv s)
    (hentry : (c.node c.root).image.header.entry ≠ 0)
    (pc : s.m.core.rip = (c.node c.root).base +
      BitVec.ofNat 64 (c.node c.root).image.entryOffset)
    (pre : ((M c.root).exports (c.node c.root).image.entryOffset).Requires s) :
    c.Runs M scratch c.root s (((M c.root).exports (c.node c.root).image.entryOffset).Ensures s) :=
  c.link proofs matching stack loaded inv (.inr ⟨hentry, rfl⟩) pc pre

end Silmaril.Elf.Link.Storeld
