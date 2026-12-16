module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution.Masks
public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Thms
public import Silmaril.SSA.SeparationInstitution.Native.Defs
public import Silmaril.SSA.SeparationInstitution.Thms

/-! # A concurrent separation logic process for a protected Sail bulk call -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.CSL

open Silmaril.SSA.SeparationInstitution
open Silmaril.SSA.RangeCSL (Agrees)
open _root_.SSA.SepAlg (emp)

abbrev Shares := Silmaril.SSA.RangeCSL.Heap (Option (BitVec 8))
abbrev resource := Native.resource Shares
/-- An owned cell (even an unwritten one) must lie inside live capacity. -/
def Supported (w : Shares) (s : Alloc.Heap) : Prop :=
  ∀ x v, w.get x = some v → ∃ b ∈ s.table.live, Silmaril.SSA.RangeCSL.In b.base b.capacity x

variable {T L : Type} {m : Bulk.Mask}

/-- Only metadata is fixed between calls. Bytes may change subject to
resource agreement. The shared invariant owns no fractional bytes. -/
def bank (s : Alloc.Heap × L) (u : Alloc.Heap × L) : Set Shares :=
  {w | w = emp ∧ u.1.table = s.1.table ∧ u.2 = s.2}

def allowed (g : Guard T L) (t : T) (c : (bulkAPI m).Cmd) (s : Alloc.Heap × L) : Prop :=
  Bulk.Allowed ((port g c.1).policy t s) c.2.val

def post (c : (bulkAPI m).Cmd) (w : Shares) : Shares := RangeCSL.after some c.2.val w

/-- Use the actual Sail handler, with agreement of the ambient fractional
resource. Exclusion and pointer checks are independent of separation. -/
def process (g : Guard T L) (t : T) (c : (bulkAPI m).Cmd) :
    Process resource (Alloc.Heap × L) Unit :=
  .atomic
    (fun s w => ∃ r e u, bulkHandler m g t c r e s u ∧
      (r ≠ .ok c.2.val.dst ∨ ¬ RangeCSL.OwnsCall w c.2.val))
    (fun s w u z => Agrees w s.1.bytes ∧ RangeCSL.OwnsCall w c.2.val ∧
      (∃ e, bulkHandler m g t c (.ok c.2.val.dst) e s u) ∧ z = post c w)

/-- The corresponding letter above any base, including either single API. -/
def letter {I : Interface.{0, 0}} {E : Type} (t : T) (c : (bulkAPI m).Cmd) :
    Institution.WordLetter I T E m :=
  .call t (.inr c) (.ok c.2.val.dst) (.inr (c.1, t, c.2.val, .ok c.2.val.dst))

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.CSL
